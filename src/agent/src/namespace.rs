// Copyright (c) 2019 Ant Financial
//
// SPDX-License-Identifier: Apache-2.0
//

use anyhow::{anyhow, bail, Context, Result};
use nix::mount::{mount, umount2, MntFlags, MsFlags};
use nix::sched::{setns, unshare, CloneFlags};
use nix::sys::signal::{kill, Signal};
use nix::sys::wait::waitpid;
use nix::unistd::{getpid, gettid, sethostname, Pid};
use oci_spec::runtime::{Linux, LinuxIdMapping, LinuxNamespaceType, Mount};
use slog::Logger;
use std::fmt;
use std::fs;
use std::fs::File;
use std::io::{Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};
use tracing::instrument;

use crate::mount::baremount;

const PERSISTENT_NS_DIR: &str = "/var/run/sandbox-ns";
pub const NSTYPEIPC: &str = "ipc";
pub const NSTYPEUTS: &str = "uts";
pub const NSTYPEPID: &str = "pid";
const PIDNS_KEEPER_START_TIMEOUT: Duration = Duration::from_secs(5);
const PIDNS_KEEPER_ROOT: &str = "/run/kata-containers/sandbox/pidns-keeper";
// The keeper only waits for signals and reaps children.
const PIDNS_KEEPER_STACK_SIZE: usize = 64 * 1024;
const SANDBOX_SYSFS: &str = "/run/kata-containers/sandbox/sysfs";
// A mount namespace that a user namespace owns locks these flags on the
// mounts that it gets from the guest, so a bind of the copy must keep them.
const SANDBOX_SYSFS_OPTIONS: [&str; 5] = ["bind", "ro", "nosuid", "nodev", "noexec"];

/// A namespace whose PID 1 was an init container cannot be reused after that
/// container exits, even if its namespace file was pinned, so the sandbox
/// keeps a PID 1 of its own there.
#[derive(Debug)]
pub struct PidNamespaceKeeper {
    pid: Pid,
    pidfd: OwnedFd,
    namespace: File,
    stopped: bool,
}

impl PidNamespaceKeeper {
    /// Starts the keeper in a new PID namespace. `user_namespace` is the path
    /// of a user namespace to own that PID namespace, so that processes in
    /// the user namespace can join it.
    pub async fn start(user_namespace: Option<String>) -> Result<Self> {
        let mut command = Command::new("/proc/self/exe");
        command.arg("pause");
        if let Some(path) = user_namespace {
            command.arg("--user-namespace").arg(path);
        }
        tokio::task::spawn_blocking(move || Self::spawn(command))
            .await
            .context("PID namespace keeper startup task")?
    }

    /// Runs `launcher`, which starts the keeper as a child of this process
    /// and writes the keeper's PID, as launch_pidns_keeper() does.
    fn spawn(mut launcher: Command) -> Result<Self> {
        // Keep the SIGCHLD reaper from reaping the launcher, and from
        // releasing the keeper's PID before both handles are open, including
        // when the keeper exits immediately.
        let _reaper = rustjail::container::WAIT_PID_LOCKER.blocking_lock();
        // The keeper gets the read end as its stdin, and starts only when it
        // reads a byte there. This process writes it once it holds the
        // keeper's handles. A keeper that this process does not get, for
        // example because the launcher timed out, exits when the pipe closes.
        let (keeper_stdin, mut keeper_start) =
            std::io::pipe().context("create the PID namespace keeper pipe")?;
        let mut child = launcher
            .stdin(keeper_stdin)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .context("start the PID namespace keeper launcher")?;
        // Keep no copy of the read end, so that the write below fails if the
        // keeper has exited.
        drop(launcher);
        let reported = read_keeper_pid(&mut child);
        if reported.is_err() {
            let _ = child.kill();
        }
        // The launcher exits by itself once it has written the PID.
        let _ = child.wait();
        let pid = reported.context("PID namespace keeper startup")?;
        let handles = (|| -> Result<_> {
            let pidfd = pidfd_open(pid)?;
            let namespace = File::open(format!("/proc/{pid}/ns/pid"))?;
            keeper_start
                .write_all(&[0])
                .context("start the PID namespace keeper")?;
            Ok((pidfd, namespace))
        })();
        match handles {
            Ok((pidfd, namespace)) => Ok(Self {
                pid,
                pidfd,
                namespace,
                stopped: false,
            }),
            Err(error) => {
                // The keeper is our child, the reaper is excluded and no
                // workloads have joined yet.
                let _ = kill(pid, Signal::SIGKILL);
                let _ = waitpid(pid, None);
                Err(error)
            }
        }
    }

    pub fn path(&self) -> String {
        agent_fd_path(&self.namespace)
    }

    pub fn stop(&mut self) -> Result<()> {
        if self.stopped {
            return Ok(());
        }
        // A pidfd cannot signal a reused PID, even if the SIGCHLD handler
        // has already reaped the keeper. Do not wait here: the reaper needs
        // the sandbox lock held by our caller to finish namespace teardown.
        // SAFETY: pidfd is owned by self; a null siginfo requests kill semantics.
        let result = unsafe {
            libc::syscall(
                libc::SYS_pidfd_send_signal,
                self.pidfd.as_raw_fd(),
                libc::SIGKILL,
                std::ptr::null::<libc::siginfo_t>(),
                0u32,
            )
        };
        if result < 0 {
            let error = std::io::Error::last_os_error();
            if error.raw_os_error() != Some(libc::ESRCH) {
                return Err(error)
                    .with_context(|| format!("kill PID namespace keeper {}", self.pid));
            }
        }
        self.stopped = true;
        Ok(())
    }
}

impl Drop for PidNamespaceKeeper {
    fn drop(&mut self) {
        if let Err(error) = self.stop() {
            warn!(slog_scope::logger(), "failed to stop PID namespace keeper"; "error" => %error);
        }
    }
}

fn pidfd_open(pid: Pid) -> std::io::Result<OwnedFd> {
    // SAFETY: pidfd_open takes a PID and flags, with no pointers.
    let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid.as_raw(), 0u32) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    // SAFETY: the successful syscall returned a new owned fd.
    Ok(unsafe { OwnedFd::from_raw_fd(fd as i32) })
}

// Workloads see the keeper as PID 1, and its launcher starts out as the agent:
// with the guest's root directory and every capability. Unlike a pause
// container the keeper would let a workload reach the guest through
// /proc/1/root, or by attaching to it with CAP_SYS_PTRACE and running code as
// the keeper. So leave it with an empty root, no capabilities to get back out,
// and no readable memory.
fn confine_pidns_keeper_mounts(root: &Path) -> Result<()> {
    fs::create_dir_all(root).context("create the PID namespace keeper root")?;
    unshare(CloneFlags::CLONE_NEWNS).context("unshare the PID namespace keeper mounts")?;
    mount(
        None::<&str>,
        "/",
        None::<&str>,
        MsFlags::MS_REC | MsFlags::MS_PRIVATE,
        None::<&str>,
    )?;
    // Read before /proc itself is dropped below.
    let inherited = inherited_mount_points(&fs::read_to_string("/proc/self/mountinfo")?);
    mount(
        Some("tmpfs"),
        root,
        Some("tmpfs"),
        MsFlags::MS_RDONLY | MsFlags::MS_NOSUID | MsFlags::MS_NODEV | MsFlags::MS_NOEXEC,
        Some("size=4096,mode=0555"),
    )
    .context("mount the PID namespace keeper root")?;
    nix::unistd::chdir(root)?;
    // Keep cwd on the tmpfs while detaching it from the guest filesystem.
    // Unlike chroot alone, /proc/<pid>/root/.. cannot walk out of this mount.
    // This also works on initrd rootfs, where pivot_root is unavailable.
    umount2(root, MntFlags::MNT_DETACH).context("detach the PID namespace keeper root")?;
    // The new mount namespace holds a copy of every guest mount, and would
    // keep volumes the agent unmounts later busy for as long as the sandbox
    // lives. The guest root cannot be unmounted, and is always there anyway.
    for mount_point in inherited.iter().rev().filter(|path| path.as_str() != "/") {
        match umount2(mount_point.as_str(), MntFlags::MNT_DETACH) {
            // Already gone along with a parent mount.
            Ok(()) | Err(nix::errno::Errno::EINVAL) | Err(nix::errno::Errno::ENOENT) => (),
            Err(error) => {
                return Err(error).with_context(|| format!("release inherited mount {mount_point}"))
            }
        }
    }
    nix::unistd::chroot(".").context("chroot the PID namespace keeper")?;
    nix::unistd::chdir("/").context("enter the PID namespace keeper root")?;
    Ok(())
}

fn drop_pidns_keeper_privileges() -> Result<()> {
    capctl::prctl::set_no_new_privs()
        .map_err(|e| anyhow!("set no new privileges for the PID namespace keeper: {e}"))?;
    capctl::ambient::clear()
        .and_then(|_| capctl::bounding::clear())
        .and_then(|_| capctl::CapState::empty().set_current())
        .map_err(|e| anyhow!("drop the PID namespace keeper capabilities: {e}"))?;
    capctl::prctl::set_dumpable(false)
        .map_err(|e| anyhow!("make the PID namespace keeper non-dumpable: {e}"))?;
    Ok(())
}

fn inherited_mount_points(mountinfo: &str) -> Vec<String> {
    mountinfo
        .lines()
        .filter_map(|line| line.split(' ').nth(4))
        .map(|path| {
            // The kernel writes space, tab, newline and backslash as octal.
            let mut bytes = Vec::with_capacity(path.len());
            let mut rest = path.as_bytes();
            while let Some((&byte, tail)) = rest.split_first() {
                let escaped = (byte == b'\\' && tail.len() >= 3)
                    .then(|| std::str::from_utf8(&tail[..3]).ok())
                    .flatten()
                    .and_then(|digits| u8::from_str_radix(digits, 8).ok());
                match escaped {
                    Some(value) => {
                        bytes.push(value);
                        rest = &tail[3..];
                    }
                    None => {
                        bytes.push(byte);
                        rest = tail;
                    }
                }
            }
            String::from_utf8_lossy(&bytes).into_owned()
        })
        .collect()
}

/// The `pause` subcommand. It starts the keeper and writes the keeper's PID
/// for the agent, as launch_pidns_keeper() describes.
pub fn run_pidns_keeper(user_namespace: Option<&Path>) -> Result<()> {
    // Open it before the confinement removes /proc.
    let user_namespace = user_namespace
        .map(File::open)
        .transpose()
        .context("open the user namespace for the PID namespace keeper")?;
    launch_pidns_keeper(Path::new(PIDNS_KEEPER_ROOT), user_namespace.as_ref())
}

/// Starts the keeper as PID 1 of a new PID namespace, which `user_namespace`
/// owns if it is given, and writes the keeper's PID to stdout. This process
/// must have a single thread, as a process with more threads cannot join a
/// user namespace. CLONE_PARENT makes the keeper a child of the agent, which
/// started this process. The keeper starts when it reads a byte on the stdin
/// that it gets from this process, and exits when stdin closes without one.
///
/// The first process in a PID namespace must come from a process that
/// unshared the namespace. Until that first process exists, Linux before 7.1
/// does not let other processes open the namespace, and so join it. So this
/// process confines itself, joins the user namespace, unshares the PID
/// namespace and forks the keeper, which gets the confinement, the
/// credentials and the signal mask. The keeper does not run a new program,
/// so the guest user namespace stays the owner of its memory, and the keeper
/// is not dumpable: a process in `user_namespace` cannot trace the keeper or
/// read its memory, files and root without privilege in the guest user
/// namespace.
fn launch_pidns_keeper(root: &Path, user_namespace: Option<&File>) -> Result<()> {
    let signals = pidns_keeper_signals()?;
    // Do this first, with the privilege of the guest user namespace: it then
    // owns the keeper's mount namespace, and the inherited mounts can go.
    confine_pidns_keeper_mounts(root)?;
    if let Some(user_namespace) = user_namespace {
        // This gives every capability in the user namespace, which then owns
        // the PID namespace that is unshared next.
        setns(user_namespace, CloneFlags::CLONE_NEWUSER)
            .context("join the user namespace of the PID namespace keeper")?;
    }
    unshare(CloneFlags::CLONE_NEWPID).context("unshare the PID namespace of the keeper")?;
    drop_pidns_keeper_privileges()?;
    let keeper: nix::sched::CloneCb = Box::new(move || {
        // The keeper needs no files but stdin, and must not keep the pipes of
        // the process that started the launcher open.
        // SAFETY: close_range takes integers, with no pointers.
        unsafe { libc::syscall(libc::SYS_close_range, 1u32, u32::MAX, 0u32) };
        // SAFETY: stdin stays open until it is closed below.
        let stdin = unsafe { std::os::fd::BorrowedFd::borrow_raw(libc::STDIN_FILENO) };
        let mut start = [0];
        let started = loop {
            match nix::unistd::read(stdin, &mut start) {
                Err(nix::errno::Errno::EINTR) => continue,
                result => break result == Ok(1),
            }
        };
        let _ = nix::unistd::close(libc::STDIN_FILENO);
        if started {
            let _ = reap_pidns_keeper(signals);
        }
        1
    });
    let mut stack = vec![0; PIDNS_KEEPER_STACK_SIZE];
    // SAFETY: this process has a single thread, so the child holds no lock
    // that another thread took. The keeper only makes system calls, which do
    // not overflow its stack.
    let keeper = unsafe {
        nix::sched::clone(
            keeper,
            &mut stack,
            // The agent reaps the keeper, and stops it with its pidfd.
            CloneFlags::CLONE_PARENT,
            Some(libc::SIGCHLD),
        )
    }
    .context("start the PID namespace keeper")?;
    if let Err(error) = nix::unistd::write(std::io::stdout(), &keeper.as_raw().to_ne_bytes()) {
        // The agent cannot stop a keeper that it does not know.
        let _ = kill(keeper, Signal::SIGKILL);
        return Err(error).context("write the PID of the PID namespace keeper");
    }
    Ok(())
}

/// Reads the keeper's PID from the launcher, waiting at most until the
/// startup timeout.
fn read_keeper_pid(launcher: &mut Child) -> Result<Pid> {
    let mut output = launcher
        .stdout
        .take()
        .context("missing keeper launcher pipe")?;
    let started = Instant::now();
    loop {
        let remaining = PIDNS_KEEPER_START_TIMEOUT.saturating_sub(started.elapsed());
        let mut descriptor = libc::pollfd {
            fd: output.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        // output owns this descriptor and remains alive until poll returns.
        let result = unsafe { libc::poll(&mut descriptor, 1, remaining.as_millis() as i32) };
        if result == 0 {
            bail!("timed out waiting for the PID namespace keeper");
        }
        if result < 0 {
            let error = std::io::Error::last_os_error();
            if error.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error.into());
        }
        let mut pid = [0; std::mem::size_of::<libc::pid_t>()];
        output
            .read_exact(&mut pid)
            .context("keeper launcher exited before starting the keeper")?;
        return Ok(Pid::from_raw(libc::pid_t::from_ne_bytes(pid)));
    }
}

fn pidns_keeper_signals() -> Result<nix::sys::signal::SigSet> {
    use nix::sys::signal::{pthread_sigmask, SigSet, SigmaskHow};
    let mut signals = SigSet::empty();
    // Blocked SIGCHLD remains pending for sigwait even without a handler.
    // Leave TERM/INT at their defaults so namespace PID 1 ignores them.
    signals.add(Signal::SIGCHLD);
    pthread_sigmask(SigmaskHow::SIG_BLOCK, Some(&signals), None)?;
    Ok(signals)
}

// Returns only on an error.
fn reap_pidns_keeper(signals: nix::sys::signal::SigSet) -> nix::Result<()> {
    use nix::sys::wait::{WaitPidFlag, WaitStatus};
    loop {
        loop {
            match waitpid(None, Some(WaitPidFlag::WNOHANG)) {
                Ok(WaitStatus::StillAlive) | Err(nix::errno::Errno::ECHILD) => break,
                Ok(_) => (),
                Err(nix::errno::Errno::EINTR) => continue,
                Err(error) => return Err(error),
            }
        }
        signals.wait()?;
    }
}

/// The user namespace that a sandbox's containers share when they ask for a
/// user namespace.
///
/// The guest's user namespace owns the sandbox's shared IPC and UTS
/// namespaces, and a process in another user namespace cannot join those.
/// So this user namespace comes with IPC and UTS namespaces of its own. The
/// first container that asks for a user namespace creates it with its UID
/// and GID mappings, and the others must have the same mappings.
#[derive(Debug)]
pub struct SandboxUserNamespace {
    user: File,
    ipc: File,
    uts: File,
    uid_mappings: Vec<(u32, u32, u32)>,
    gid_mappings: Vec<(u32, u32, u32)>,
    sysfs: Option<PathBuf>,
}

impl SandboxUserNamespace {
    pub async fn start(
        hostname: &str,
        uid_mappings: &[LinuxIdMapping],
        gid_mappings: &[LinuxIdMapping],
    ) -> Result<Self> {
        let hostname = hostname.to_string();
        let (uids, gids) = (uid_mappings.to_vec(), gid_mappings.to_vec());
        tokio::task::spawn_blocking(move || {
            Self::create(
                holder_command(),
                &hostname,
                &uids,
                &gids,
                Path::new(SANDBOX_SYSFS),
            )
        })
        .await
        .context("sandbox user namespace setup task")?
    }

    fn create(
        holder: Command,
        hostname: &str,
        uids: &[LinuxIdMapping],
        gids: &[LinuxIdMapping],
        sysfs: &Path,
    ) -> Result<Self> {
        let uid_mappings = id_mappings(uids);
        let gid_mappings = id_mappings(gids);
        // rustjail becomes root in the user namespace when it joins it.
        if !maps_root(&uid_mappings) || !maps_root(&gid_mappings) {
            bail!("a sandbox user namespace must map UID and GID 0");
        }
        let hostname = hostname.to_string();
        let [user, ipc, uts] = hold_namespaces(
            holder,
            move || {
                // With CLONE_NEWUSER, unshare creates the user namespace first
                // and makes it the owner of the other namespaces it creates.
                unshare(
                    CloneFlags::CLONE_NEWUSER | CloneFlags::CLONE_NEWIPC | CloneFlags::CLONE_NEWUTS,
                )?;
                if !hostname.is_empty() {
                    sethostname(&hostname)?;
                }
                Ok(())
            },
            |pid| {
                write_id_mappings(pid, "uid_map", &uid_mappings)?;
                write_id_mappings(pid, "gid_map", &gid_mappings)?;
                let open = |kind: &str| {
                    File::open(format!("/proc/{pid}/ns/{kind}"))
                        .with_context(|| format!("open the sandbox {kind} namespace"))
                };
                Ok([open("user")?, open("ipc")?, open("uts")?])
            },
        )?;
        // Dropping it on an error below releases what was set up.
        let namespace = Self {
            user,
            ipc,
            uts,
            uid_mappings,
            gid_mappings,
            sysfs: Some(sysfs.to_path_buf()),
        };
        mount_sysfs_copy(sysfs)?;
        Ok(namespace)
    }

    pub fn user_path(&self) -> String {
        agent_fd_path(&self.user)
    }

    pub fn ipc_path(&self) -> String {
        agent_fd_path(&self.ipc)
    }

    pub fn uts_path(&self) -> String {
        agent_fd_path(&self.uts)
    }

    /// Containers share the user namespace only if they map IDs the same way.
    pub fn check_mappings(&self, uids: &[LinuxIdMapping], gids: &[LinuxIdMapping]) -> Result<()> {
        if id_mappings(uids) != self.uid_mappings || id_mappings(gids) != self.gid_mappings {
            bail!("container ID mappings differ from the sandbox user namespace mappings");
        }
        Ok(())
    }

    /// A container in the user namespace cannot mount sysfs, which needs
    /// privilege over the guest network namespace that it shares. Bind a
    /// read-only copy of the guest's sysfs, without its submounts such as the
    /// guest cgroup hierarchy, in place of each read-only sysfs mount.
    pub fn replace_sysfs_mounts(&self, mounts: &mut [Mount]) -> Result<()> {
        let source = self
            .sysfs
            .as_ref()
            .ok_or_else(|| anyhow!("the sandbox sysfs copy was released"))?;
        bind_sysfs_copy(mounts, source);
        Ok(())
    }

    /// Unmounts the sysfs copy. The namespaces go away with the last handle.
    pub fn release(&mut self) -> Result<()> {
        let Some(sysfs) = self.sysfs.take() else {
            return Ok(());
        };
        let unmounted = match umount2(sysfs.as_path(), MntFlags::MNT_DETACH) {
            // Not mounted, when setup failed before the bind.
            Ok(()) | Err(nix::errno::Errno::EINVAL) | Err(nix::errno::Errno::ENOENT) => Ok(()),
            Err(error) => Err(error).context("unmount the sandbox sysfs copy"),
        };
        let removed = match fs::remove_dir(&sysfs) {
            Err(error) if error.kind() != std::io::ErrorKind::NotFound => {
                Err(error).context("remove the sandbox sysfs directory")
            }
            _ => Ok(()),
        };
        unmounted.and(removed)
    }
}

impl Drop for SandboxUserNamespace {
    fn drop(&mut self) {
        if let Err(error) = self.release() {
            warn!(slog_scope::logger(), "failed to release the sandbox user namespace"; "error" => %error);
        }
    }
}

/// Whether a container asks for a new namespace of a type, rather than giving
/// the path of one to join.
pub fn creates_namespace(linux: &Linux, typ: LinuxNamespaceType) -> bool {
    linux.namespaces().iter().flatten().any(|namespace| {
        namespace.typ() == typ
            && namespace
                .path()
                .as_ref()
                .is_none_or(|path| path.as_os_str().is_empty())
    })
}

/// Whether a container asks for a new user namespace. Such a container gets
/// the sandbox user namespace.
pub fn requests_user_namespace(linux: &Linux) -> bool {
    creates_namespace(linux, LinuxNamespaceType::User)
}

// rustjail reexecs before joining, so refer to the agent's fd table.
fn agent_fd_path(file: &File) -> String {
    format!("/proc/{}/fd/{}", getpid(), file.as_raw_fd())
}

fn id_mappings(mappings: &[LinuxIdMapping]) -> Vec<(u32, u32, u32)> {
    let mut result: Vec<_> = mappings
        .iter()
        .filter(|m| m.size() != 0)
        .map(|m| (m.container_id(), m.host_id(), m.size()))
        .collect();
    result.sort_unstable();
    result
}

fn maps_root(mappings: &[(u32, u32, u32)]) -> bool {
    mappings
        .iter()
        .any(|&(container_id, _, _)| container_id == 0)
}

fn write_id_mappings(pid: u32, file: &str, mappings: &[(u32, u32, u32)]) -> Result<()> {
    let data: String = mappings
        .iter()
        .map(|(container_id, host_id, size)| format!("{container_id} {host_id} {size}\n"))
        .collect();
    fs::write(format!("/proc/{pid}/{file}"), data)
        .with_context(|| format!("write the sandbox user namespace {file}"))
}

fn bind_sysfs_copy(mounts: &mut [Mount], source: &Path) {
    for m in mounts.iter_mut() {
        let read_only_sysfs = m.typ().as_deref() == Some("sysfs")
            && m.options().iter().flatten().any(|option| option == "ro");
        if read_only_sysfs {
            m.set_typ(Some("bind".to_string()));
            m.set_source(Some(source.to_path_buf()));
            m.set_options(Some(
                SANDBOX_SYSFS_OPTIONS
                    .iter()
                    .map(|o| o.to_string())
                    .collect(),
            ));
        }
    }
}

fn mount_sysfs_copy(target: &Path) -> Result<()> {
    fs::create_dir_all(target).context("create the sandbox sysfs directory")?;
    // Without MS_REC, so that the copy has no submounts.
    mount(
        Some("/sys"),
        target,
        None::<&str>,
        MsFlags::MS_BIND,
        None::<&str>,
    )
    .context("bind the guest sysfs")?;
    mount(
        None::<&str>,
        target,
        None::<&str>,
        MsFlags::MS_BIND
            | MsFlags::MS_REMOUNT
            | MsFlags::MS_RDONLY
            | MsFlags::MS_NOSUID
            | MsFlags::MS_NODEV
            | MsFlags::MS_NOEXEC,
        None::<&str>,
    )
    .context("make the sandbox sysfs copy read-only")
}

/// Starts `holder` in the namespaces that `enter` sets up before it runs the
/// holder, and returns what `open` makes from the holder's PID: handles that
/// keep the namespaces after the holder is gone.
fn hold_namespaces<T>(
    mut holder: Command,
    enter: impl FnMut() -> std::io::Result<()> + Send + Sync + 'static,
    open: impl FnOnce(u32) -> Result<T>,
) -> Result<T> {
    // SAFETY: enter runs between fork and exec, and only makes system calls.
    unsafe { holder.pre_exec(enter) };
    holder
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    // Keep the SIGCHLD reaper from releasing the PID while it names the holder.
    let _reaper = rustjail::container::WAIT_PID_LOCKER.blocking_lock();
    let mut child = holder.spawn().context("start the namespace holder")?;
    let opened = open(child.id());
    let stopped = child
        .kill()
        .and_then(|()| child.wait())
        .context("stop the namespace holder");
    match opened {
        Ok(handles) => stopped.map(|_| handles),
        Err(error) => {
            if let Err(stop_error) = stopped {
                warn!(slog_scope::logger(), "failed to stop the namespace holder"; "error" => %stop_error);
            }
            Err(error)
        }
    }
}

fn holder_command() -> Command {
    let mut command = Command::new("/proc/self/exe");
    command.arg("hold-namespaces");
    command
}

/// The agent stops the holder once it has handles to the holder's namespaces.
/// The end of the input also stops it, if the agent goes away first.
pub fn run_namespace_holder() -> Result<()> {
    std::io::copy(&mut std::io::stdin(), &mut std::io::sink())?;
    Ok(())
}

#[instrument]
pub fn get_current_thread_ns_path(ns_type: &str) -> String {
    format!("/proc/{}/task/{}/ns/{}", getpid(), gettid(), ns_type)
}

#[derive(Debug)]
pub struct Namespace {
    logger: Logger,
    pub path: String,
    persistent_ns_dir: String,
    ns_type: NamespaceType,
    //only used for uts namespace
    pub hostname: Option<String>,
}

impl Namespace {
    #[instrument]
    pub fn new(logger: &Logger) -> Self {
        Namespace {
            logger: logger.clone(),
            path: String::from(""),
            persistent_ns_dir: String::from(PERSISTENT_NS_DIR),
            ns_type: NamespaceType::Ipc,
            hostname: None,
        }
    }

    #[instrument]
    pub fn get_ipc(mut self) -> Self {
        self.ns_type = NamespaceType::Ipc;
        self
    }

    #[instrument]
    pub fn get_uts(mut self, hostname: &str) -> Self {
        self.ns_type = NamespaceType::Uts;
        if !hostname.is_empty() {
            self.hostname = Some(String::from(hostname));
        }
        self
    }

    #[instrument]
    pub fn get_pid(mut self) -> Self {
        self.ns_type = NamespaceType::Pid;
        self
    }

    #[allow(dead_code)]
    pub fn set_root_dir(mut self, dir: &str) -> Self {
        self.persistent_ns_dir = dir.to_string();
        self
    }

    // setup creates persistent namespace without switching to it.
    // Note, pid namespaces cannot be persisted.
    #[instrument]
    #[allow(clippy::question_mark)]
    pub async fn setup(mut self) -> Result<Self> {
        fs::create_dir_all(&self.persistent_ns_dir)?;

        let ns_path = PathBuf::from(&self.persistent_ns_dir);
        let ns_type = self.ns_type;
        if ns_type == NamespaceType::Pid {
            return Err(anyhow!("Cannot persist namespace of PID type"));
        }
        let logger = self.logger.clone();

        let new_ns_path = ns_path.join(ns_type.get());

        File::create(new_ns_path.as_path())?;

        self.path = new_ns_path.clone().into_os_string().into_string().unwrap();
        let hostname = self.hostname.clone();

        let new_thread = std::thread::spawn(move || {
            if let Err(err) = || -> Result<()> {
                let origin_ns_path = get_current_thread_ns_path(ns_type.get());

                let source = Path::new(&origin_ns_path);
                let destination = new_ns_path.as_path();

                File::open(source)?;

                // Create a new netns on the current thread.
                let cf = ns_type.get_flags();

                unshare(cf)?;

                if ns_type == NamespaceType::Uts {
                    if let Some(host) = hostname {
                        nix::unistd::sethostname(host)?;
                    }
                }
                // Bind mount the new namespace from the current thread onto the mount point to persist it.

                let mut flags = MsFlags::empty();
                flags |= MsFlags::MS_BIND | MsFlags::MS_REC;

                baremount(source, destination, "none", flags, "", &logger).map_err(|e| {
                    anyhow!(
                        "Failed to mount {:?} to {:?} with err:{:?}",
                        source,
                        destination,
                        e
                    )
                })?;

                Ok(())
            }() {
                return Err(err);
            }

            Ok(())
        });

        new_thread
            .join()
            .map_err(|e| anyhow!("Failed to join thread {:?}!", e))??;

        Ok(self)
    }
}

/// Represents the Namespace type.
#[derive(Clone, Copy, PartialEq)]
enum NamespaceType {
    Ipc,
    Uts,
    Pid,
}

impl NamespaceType {
    /// Get the string representation of the namespace type.
    pub fn get(&self) -> &str {
        match *self {
            Self::Ipc => "ipc",
            Self::Uts => "uts",
            Self::Pid => "pid",
        }
    }

    /// Get the associate flags with the namespace type.
    pub fn get_flags(&self) -> CloneFlags {
        match *self {
            Self::Ipc => CloneFlags::CLONE_NEWIPC,
            Self::Uts => CloneFlags::CLONE_NEWUTS,
            Self::Pid => CloneFlags::CLONE_NEWPID,
        }
    }
}

impl fmt::Debug for NamespaceType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.get())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        bind_sysfs_copy, Namespace, NamespaceType, PidNamespaceKeeper, SandboxUserNamespace,
        SANDBOX_SYSFS_OPTIONS,
    };
    use crate::mount::remove_mounts;
    use nix::sched::CloneFlags;
    use nix::sys::wait::waitpid;
    use oci_spec::runtime::{LinuxIdMapping, LinuxIdMappingBuilder, Mount, MountBuilder};
    use rstest::rstest;
    use std::fs::File;
    use std::os::fd::AsRawFd;
    use std::os::unix::process::CommandExt;
    use std::path::Path;
    use std::process::{Command, Output};
    use tempfile::Builder;
    use test_utils::skip_if_not_root;

    const TEST_HOSTNAME: &str = "sandbox-user-namespace";

    fn id_mapping(container_id: u32, host_id: u32, size: u32) -> LinuxIdMapping {
        LinuxIdMappingBuilder::default()
            .container_id(container_id)
            .host_id(host_id)
            .size(size)
            .build()
            .unwrap()
    }

    impl SandboxUserNamespace {
        pub(crate) fn test_namespace(sysfs: &Path) -> Self {
            let mappings = [id_mapping(0, 100000, 65536)];
            // cat holds the namespaces until it is stopped.
            Self::create(
                Command::new("cat"),
                TEST_HOSTNAME,
                &mappings,
                &mappings,
                sysfs,
            )
            .unwrap()
        }
    }

    // Runs a program the way rustjail starts a process in the sandbox user
    // namespace: it joins the user namespace, becomes root there, and then
    // joins the other namespaces in order.
    fn run_in_user_namespace(
        user: &str,
        others: &[(CloneFlags, String)],
        program: &[&str],
    ) -> std::io::Result<Output> {
        let mut joins = vec![(CloneFlags::CLONE_NEWUSER, File::open(user)?)];
        for (flags, path) in others {
            joins.push((*flags, File::open(path)?));
        }
        let mut command = Command::new(program[0]);
        command.args(&program[1..]);
        // SAFETY: the closure runs between fork and exec, and only makes
        // system calls.
        unsafe {
            command.pre_exec(move || {
                for (flags, namespace) in &joins {
                    nix::sched::setns(namespace, *flags)?;
                    if *flags == CloneFlags::CLONE_NEWUSER {
                        let gid = nix::unistd::Gid::from_raw(0);
                        nix::unistd::setresgid(gid, gid, gid)?;
                        let uid = nix::unistd::Uid::from_raw(0);
                        nix::unistd::setresuid(uid, uid, uid)?;
                    }
                }
                Ok(())
            })
        };
        command.output()
    }

    fn process_in_namespace(path: &str) -> std::process::Output {
        let path = path.to_string();
        std::thread::spawn(move || {
            let namespace = std::fs::File::open(path).unwrap();
            nix::sched::setns(namespace, CloneFlags::CLONE_NEWPID).unwrap();
            std::process::Command::new("readlink")
                .arg("/proc/self/ns/pid")
                .output()
                .unwrap()
        })
        .join()
        .unwrap()
    }

    // Starts a keeper as `kata-agent pause` does, from the child of fork in
    // place of a new agent process. Both have a single thread.
    fn test_keeper_in(user_namespace: Option<&SandboxUserNamespace>) -> PidNamespaceKeeper {
        let root = tempfile::tempdir().unwrap();
        let keeper_root = root.path().join("keeper");
        let user_namespace =
            user_namespace.map(|namespace| File::open(namespace.user_path()).unwrap());
        let mut launcher = Command::new("true");
        // SAFETY: the closure runs in the child of fork, where the C library
        // keeps memory allocation usable, and exits there.
        unsafe {
            launcher.pre_exec(move || {
                let launched = super::launch_pidns_keeper(&keeper_root, user_namespace.as_ref());
                libc::_exit(if launched.is_ok() { 0 } else { 1 })
            })
        };
        // The agent does not start the keeper from an async task either.
        std::thread::spawn(move || PidNamespaceKeeper::spawn(launcher))
            .join()
            .unwrap()
            .unwrap()
    }

    fn test_keeper() -> PidNamespaceKeeper {
        test_keeper_in(None)
    }

    impl PidNamespaceKeeper {
        pub(crate) fn test_keeper_with_pid() -> (Self, nix::unistd::Pid) {
            let keeper = test_keeper();
            let pid = keeper.pid;
            (keeper, pid)
        }

        // The pidfd becomes readable when the keeper exits. Give a signal
        // that stops the keeper time to do so.
        fn is_running(&self) -> bool {
            let mut descriptor = libc::pollfd {
                fd: self.pidfd.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            // SAFETY: descriptor is a valid pollfd that outlives the call.
            unsafe { libc::poll(&mut descriptor, 1, 200) == 0 }
        }

        fn stop_and_reap(&mut self) {
            self.stop().unwrap();
            waitpid(self.pid, None).unwrap();
        }
    }

    #[rstest]
    #[case::guest_user_namespace(false)]
    #[case::sandbox_user_namespace(true)]
    fn pidns_keeper_is_confined(#[case] sandbox: bool) {
        use std::os::unix::fs::MetadataExt;

        skip_if_not_root!();
        let dir = tempfile::tempdir().unwrap();
        let namespace =
            sandbox.then(|| SandboxUserNamespace::test_namespace(&dir.path().join("sysfs")));
        let mut keeper = test_keeper_in(namespace.as_ref());
        let task = format!("/proc/{}", keeper.pid);
        let root = format!("{task}/root");
        let identity = |path: &str| {
            let metadata = std::fs::metadata(path).unwrap();
            (metadata.dev(), metadata.ino())
        };
        let expected = identity(&root);
        for path in [
            format!("{task}/cwd"),
            format!("{root}/.."),
            format!("{root}/../../.."),
        ] {
            assert_eq!(identity(&path), expected, "{path} escapes the keeper root");
        }
        assert_eq!(std::fs::read_dir(&root).unwrap().count(), 0);
        assert_eq!(
            std::fs::write(format!("{root}/file"), b"test")
                .unwrap_err()
                .raw_os_error(),
            Some(libc::EROFS)
        );
        assert_ne!(
            std::fs::read_link(format!("{task}/ns/mnt")).unwrap(),
            std::fs::read_link("/proc/self/ns/mnt").unwrap()
        );
        // The keeper has a single thread.
        let status = std::fs::read_to_string(format!("{task}/status")).unwrap();
        let field = |name: &str| {
            status
                .lines()
                .find_map(|line| line.strip_prefix(name))
                .map(|value| value.trim().to_string())
                .unwrap_or_else(|| panic!("no {} in the keeper status", name))
        };
        for set in ["CapInh:", "CapPrm:", "CapEff:", "CapBnd:", "CapAmb:"] {
            assert_eq!(u64::from_str_radix(&field(set), 16).unwrap(), 0, "{set}");
        }
        assert_eq!(field("NoNewPrivs:"), "1");
        keeper.stop_and_reap();
    }

    #[rstest]
    #[case::guest_user_namespace(false)]
    #[case::sandbox_user_namespace(true)]
    fn shared_pidns_keeper_is_pid_1(#[case] sandbox: bool) {
        skip_if_not_root!();
        let dir = tempfile::tempdir().unwrap();
        let namespace =
            sandbox.then(|| SandboxUserNamespace::test_namespace(&dir.path().join("sysfs")));
        let mut keeper = test_keeper_in(namespace.as_ref());
        // Containers that share the PID namespace get this path.
        assert_eq!(
            std::fs::read_link(format!("/proc/{}/ns/pid", keeper.pid)).unwrap(),
            std::fs::read_link(keeper.path()).unwrap()
        );
        // NSpid has the PID of the keeper in each of its PID namespaces, with
        // its own namespace last.
        let status = std::fs::read_to_string(format!("/proc/{}/status", keeper.pid)).unwrap();
        let nspid: Vec<_> = status
            .lines()
            .find_map(|line| line.strip_prefix("NSpid:"))
            .unwrap()
            .split_whitespace()
            .collect();
        assert_eq!(nspid, [keeper.pid.to_string().as_str(), "1"]);
        keeper.stop_and_reap();
    }

    #[test]
    fn inherited_mount_points_are_unescaped() {
        let mountinfo = "22 1 0:21 / / rw - ext4 /dev/vda1 rw\n\
                         23 22 0:22 / /run rw shared:2 - tmpfs tmpfs rw\n\
                         24 23 0:23 / /run/a\\040b\\134c rw - tmpfs tmpfs rw\n";
        assert_eq!(
            super::inherited_mount_points(mountinfo),
            ["/", "/run", "/run/a b\\c"]
        );
    }

    #[test]
    fn pidns_keeper_releases_inherited_mounts() {
        skip_if_not_root!();
        let volume = tempfile::tempdir().unwrap();
        nix::mount::mount(
            Some("tmpfs"),
            volume.path(),
            Some("tmpfs"),
            nix::mount::MsFlags::empty(),
            None::<&str>,
        )
        .unwrap();
        let volume = scopeguard::guard(volume, |volume| {
            let _ = nix::mount::umount(volume.path());
        });
        let marker = volume.path().join("marker");
        File::create(&marker).unwrap();

        let mut keeper = test_keeper();
        let namespace = File::open(format!("/proc/{}/ns/mnt", keeper.pid)).unwrap();
        let pinned = std::thread::spawn(move || {
            // A mount namespace cannot be joined while sharing filesystem
            // state with the other test threads.
            nix::sched::unshare(CloneFlags::CLONE_FS).unwrap();
            nix::sched::setns(namespace, CloneFlags::CLONE_NEWNS).unwrap();
            marker.exists()
        })
        .join()
        .unwrap();
        assert!(!pinned, "the keeper still holds a mount it inherited");
        keeper.stop_and_reap();
    }

    #[test]
    fn shared_pidns_ignores_workload_termination_signals() {
        skip_if_not_root!();
        let mut keeper = test_keeper();
        for _ in 0..2 {
            let namespace = File::open(keeper.path()).unwrap();
            let status = std::thread::spawn(move || {
                nix::sched::setns(namespace, CloneFlags::CLONE_NEWPID).unwrap();
                capctl::prctl::set_no_new_privs().unwrap();
                capctl::CapState::empty().set_current().unwrap();
                std::process::Command::new("sh")
                    .args(["-c", "kill -TERM 1 && kill -INT 1"])
                    .status()
                    .unwrap()
            })
            .join()
            .unwrap();
            assert!(status.success());
            assert!(keeper.is_running());
        }
        keeper.stop_and_reap();
    }

    #[test]
    fn shared_pidns_rejects_keeper_early_exit() {
        skip_if_not_root!();
        assert!(PidNamespaceKeeper::spawn(std::process::Command::new("true")).is_err());
    }

    #[test]
    fn shared_pidns_keeper_exits_when_startup_fails() {
        use nix::sys::signal::{kill, Signal};
        use std::io::Read;

        skip_if_not_root!();
        let root = tempfile::tempdir().unwrap();
        let keeper_root = root.path().join("keeper");
        // The launcher gives the keeper's PID to the test in place of
        // spawn(), as if it had been stopped before it could write it.
        let (mut report, reported) = std::io::pipe().unwrap();
        let mut launcher = Command::new("true");
        // SAFETY: as in test_keeper_in().
        unsafe {
            launcher.pre_exec(move || {
                // spawn() reads the end of its pipe only once the keeper exists.
                let _stdout = libc::dup(libc::STDOUT_FILENO);
                libc::dup2(reported.as_raw_fd(), libc::STDOUT_FILENO);
                let launched = super::launch_pidns_keeper(&keeper_root, None);
                libc::_exit(if launched.is_ok() { 0 } else { 1 })
            })
        };
        let started = std::thread::spawn(move || PidNamespaceKeeper::spawn(launcher))
            .join()
            .unwrap();
        assert!(started.is_err());
        let mut pid = [0; std::mem::size_of::<libc::pid_t>()];
        report.read_exact(&mut pid).unwrap();
        let pid = nix::unistd::Pid::from_raw(libc::pid_t::from_ne_bytes(pid));
        let pidfd = super::pidfd_open(pid).unwrap();
        let mut descriptor = libc::pollfd {
            fd: pidfd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        // SAFETY: descriptor is a valid pollfd that outlives the call.
        let exited = unsafe { libc::poll(&mut descriptor, 1, 5000) } == 1;
        let _ = kill(pid, Signal::SIGKILL);
        waitpid(pid, None).unwrap();
        assert!(exited, "the keeper outlived the failed startup");
    }

    #[test]
    fn shared_pidns_cleanup_tolerates_signal_reaper() {
        skip_if_not_root!();
        let mut keeper = test_keeper();
        let path = keeper.path();
        let namespace = std::fs::read_link(&path).unwrap();
        // Model the agent SIGCHLD handler reaping the keeper before stop.
        nix::sys::signal::kill(keeper.pid, nix::sys::signal::Signal::SIGKILL).unwrap();
        waitpid(keeper.pid, None).unwrap();
        assert_eq!(std::fs::read_link(&path).unwrap(), namespace);
        keeper.stop().unwrap();
    }

    #[test]
    fn shared_pidns_survives_workload_exit_and_is_cleaned_up() {
        skip_if_not_root!();
        let mut keeper = test_keeper();
        let path = keeper.path();
        let expected = std::fs::read_link(&path).unwrap();
        assert_ne!(expected, std::fs::read_link("/proc/self/ns/pid").unwrap());

        // Each command is a separate workload and exits before the next joins.
        for _ in 0..2 {
            let output = process_in_namespace(&path);
            assert!(output.status.success());
            assert_eq!(
                String::from_utf8(output.stdout).unwrap().trim(),
                expected.to_str().unwrap()
            );
        }
        keeper.stop_and_reap();
        drop(keeper);
        assert!(!std::path::Path::new(&path).exists());
    }

    #[test]
    fn shared_pidns_keepers_are_isolated() {
        skip_if_not_root!();
        let mut first = test_keeper();
        let mut second = test_keeper();
        assert_ne!(
            std::fs::read_link(first.path()).unwrap(),
            std::fs::read_link(second.path()).unwrap()
        );
        first.stop_and_reap();
        second.stop_and_reap();
    }

    #[test]
    fn shared_pidns_stop_does_not_wait_for_unreaped_workload() {
        skip_if_not_root!();
        let mut keeper = test_keeper();
        let namespace = File::open(keeper.path()).unwrap();
        let mut workload = std::thread::spawn(move || {
            nix::sched::setns(namespace, CloneFlags::CLONE_NEWPID).unwrap();
            std::process::Command::new("sleep")
                .arg("60")
                .spawn()
                .unwrap()
        })
        .join()
        .unwrap();
        let (stopped_tx, stopped_rx) = std::sync::mpsc::channel();
        let reaper = std::thread::spawn(move || {
            // Unblock a broken stop implementation after a deadline, so a
            // regression fails the test instead of hanging the test suite.
            let stopped = stopped_rx
                .recv_timeout(std::time::Duration::from_secs(5))
                .is_ok();
            workload.wait().unwrap();
            stopped
        });
        keeper.stop().unwrap();
        // Namespace PID 1 cannot finish exiting until this agent-parented
        // workload is reaped. stop must return so the reaper can do that.
        let _ = stopped_tx.send(());
        assert!(
            reaper.join().unwrap(),
            "stop waited for the workload reaper"
        );
        waitpid(keeper.pid, None).unwrap();
    }

    #[test]
    fn shared_pidns_joinable_from_sandbox_user_namespace() {
        skip_if_not_root!();
        let dir = tempfile::tempdir().unwrap();
        let namespace = SandboxUserNamespace::test_namespace(&dir.path().join("sysfs"));
        let mut keeper = test_keeper_in(Some(&namespace));
        let path = keeper.path();
        let expected = std::fs::read_link(&path).unwrap();
        // rustjail joins the PID namespace after the user namespace.
        let output = run_in_user_namespace(
            &namespace.user_path(),
            &[(CloneFlags::CLONE_NEWPID, path.clone())],
            &["readlink", "/proc/self/ns/pid_for_children"],
        )
        .unwrap_or_else(|e| panic!("join the shared PID namespace: {}", e));
        assert!(output.status.success(), "{:?}", output);
        assert_eq!(
            String::from_utf8(output.stdout).unwrap().trim(),
            expected.to_str().unwrap()
        );
        // A container without a user namespace can join it too.
        let output = process_in_namespace(&path);
        assert!(output.status.success(), "{:?}", output);
        assert_eq!(
            String::from_utf8(output.stdout).unwrap().trim(),
            expected.to_str().unwrap()
        );
        keeper.stop_and_reap();
    }

    #[test]
    fn shared_pidns_keeper_resists_sandbox_user_namespace_root() {
        skip_if_not_root!();
        let dir = tempfile::tempdir().unwrap();
        let namespace = SandboxUserNamespace::test_namespace(&dir.path().join("sysfs"));
        let mut keeper = test_keeper_in(Some(&namespace));
        let root = format!("/proc/{}/root/", keeper.pid);
        // Privilege in the guest user namespace can look inside the keeper.
        assert_eq!(std::fs::read_dir(&root).unwrap().count(), 0);
        // Root in the sandbox user namespace has every capability there,
        // CAP_KILL and CAP_SYS_PTRACE too. The inner shell runs in the shared
        // PID namespace, where the keeper is PID 1.
        let script = format!("sh -c 'kill -KILL 1' && echo signalled && ls {root}");
        let output = run_in_user_namespace(
            &namespace.user_path(),
            &[(CloneFlags::CLONE_NEWPID, keeper.path())],
            &["sh", "-c", &script],
        )
        .unwrap();
        assert_eq!(
            String::from_utf8_lossy(&output.stdout).trim(),
            "signalled",
            "{:?}",
            output
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("Permission denied"),
            "{:?}",
            output
        );
        // Nor can it join the keeper's mount namespace.
        let error = run_in_user_namespace(
            &namespace.user_path(),
            &[(
                CloneFlags::CLONE_NEWNS,
                format!("/proc/{}/ns/mnt", keeper.pid),
            )],
            &["true"],
        )
        .unwrap_err();
        assert_eq!(error.raw_os_error(), Some(libc::EPERM));
        assert!(keeper.is_running());
        keeper.stop_and_reap();
    }

    #[tokio::test]
    async fn test_setup_persistent_ns() {
        skip_if_not_root!();
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());
        let tmpdir = Builder::new().prefix("ipc").tempdir().unwrap();

        let ns_ipc = Namespace::new(&logger)
            .get_ipc()
            .set_root_dir(tmpdir.path().to_str().unwrap())
            .setup()
            .await;

        assert!(ns_ipc.is_ok());
        assert!(remove_mounts(&[ns_ipc.unwrap().path]).is_ok());

        let logger = slog::Logger::root(slog::Discard, o!());
        let tmpdir = Builder::new().prefix("uts").tempdir().unwrap();

        let ns_uts = Namespace::new(&logger)
            .get_uts("test_hostname")
            .set_root_dir(tmpdir.path().to_str().unwrap())
            .setup()
            .await;

        assert!(ns_uts.is_ok());
        assert!(remove_mounts(&[ns_uts.unwrap().path]).is_ok());

        // Check it cannot persist pid namespaces.
        let logger = slog::Logger::root(slog::Discard, o!());
        let tmpdir = Builder::new().prefix("pid").tempdir().unwrap();

        let ns_pid = Namespace::new(&logger)
            .get_pid()
            .set_root_dir(tmpdir.path().to_str().unwrap())
            .setup()
            .await;

        assert!(ns_pid.is_err());
    }

    #[rstest]
    #[case::ipc(NamespaceType::Ipc, "ipc", CloneFlags::CLONE_NEWIPC)]
    #[case::uts(NamespaceType::Uts, "uts", CloneFlags::CLONE_NEWUTS)]
    #[case::pid(NamespaceType::Pid, "pid", CloneFlags::CLONE_NEWPID)]
    fn test_namespace_type(
        #[case] ns_type: NamespaceType,
        #[case] ns_name: &str,
        #[case] ns_flag: CloneFlags,
    ) {
        assert_eq!(ns_name, ns_type.get());
        assert_eq!(ns_flag, ns_type.get_flags());
    }

    #[test]
    fn test_new() {
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());
        let ns_ipc = Namespace::new(&logger);
        assert_eq!(NamespaceType::Ipc, ns_ipc.ns_type);
    }

    #[test]
    fn test_get_ipc() {
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());

        let ns_ipc = Namespace::new(&logger).get_ipc();
        assert_eq!(NamespaceType::Ipc, ns_ipc.ns_type);
    }

    #[test]
    fn test_get_uts_with_hostname() {
        let hostname = String::from("a.test.com");
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());

        let ns_uts = Namespace::new(&logger).get_uts(hostname.as_str());
        assert_eq!(NamespaceType::Uts, ns_uts.ns_type);
        assert!(ns_uts.hostname.is_some());
    }

    #[test]
    fn test_get_uts() {
        let hostname = String::from("");
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());

        let ns_uts = Namespace::new(&logger).get_uts(hostname.as_str());
        assert_eq!(NamespaceType::Uts, ns_uts.ns_type);
        assert!(ns_uts.hostname.is_none());
    }

    #[test]
    fn test_get_pid() {
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());

        let ns_pid = Namespace::new(&logger).get_pid();
        assert_eq!(NamespaceType::Pid, ns_pid.ns_type);
    }

    #[test]
    fn test_set_root_dir() {
        // Create dummy logger and temp folder.
        let logger = slog::Logger::root(slog::Discard, o!());
        let tmpdir = Builder::new().prefix("pid").tempdir().unwrap();

        let ns_root = Namespace::new(&logger).set_root_dir(tmpdir.path().to_str().unwrap());
        assert_eq!(NamespaceType::Ipc, ns_root.ns_type);
        assert_eq!(ns_root.persistent_ns_dir, tmpdir.path().to_str().unwrap());
    }

    #[rstest]
    #[case::namespace_type_get_ipc(NamespaceType::Ipc, "ipc")]
    #[case::namespace_type_get_uts(NamespaceType::Uts, "uts")]
    #[case::namespace_type_get_pid(NamespaceType::Pid, "pid")]
    fn test_namespace_type_get(#[case] ns_type: NamespaceType, #[case] ns_name: &str) {
        assert_eq!(ns_name, ns_type.get())
    }

    #[rstest]
    #[case::namespace_type_get_flags_ipc(NamespaceType::Ipc, CloneFlags::CLONE_NEWIPC)]
    #[case::namespace_type_get_flags_uts(NamespaceType::Uts, CloneFlags::CLONE_NEWUTS)]
    #[case::namespace_type_get_flags_pid(NamespaceType::Pid, CloneFlags::CLONE_NEWPID)]
    fn test_namespace_type_get_flags(#[case] ns_type: NamespaceType, #[case] ns_flag: CloneFlags) {
        // Run the tests
        assert_eq!(ns_flag, ns_type.get_flags())
    }

    #[rstest]
    #[case::sandbox_namespaces(false, None)]
    #[case::guest_namespaces(true, Some(libc::EPERM))]
    fn sandbox_user_namespace_owns_ipc_and_uts(#[case] guest: bool, #[case] error: Option<i32>) {
        skip_if_not_root!();
        let root = tempfile::tempdir().unwrap();
        let namespace = SandboxUserNamespace::test_namespace(&root.path().join("sysfs"));
        let (ipc, uts) = if guest {
            (
                "/proc/self/ns/ipc".to_string(),
                "/proc/self/ns/uts".to_string(),
            )
        } else {
            (namespace.ipc_path(), namespace.uts_path())
        };
        let joins = [
            (CloneFlags::CLONE_NEWIPC, ipc),
            (CloneFlags::CLONE_NEWUTS, uts),
        ];
        let link = |path: String| std::fs::read_link(path).unwrap().display().to_string();
        let expected = [
            link(namespace.user_path()),
            link(namespace.ipc_path()),
            link(namespace.uts_path()),
            TEST_HOSTNAME.to_string(),
        ];
        // Two containers of the sandbox get the same namespaces.
        for _ in 0..2 {
            let result = run_in_user_namespace(
                &namespace.user_path(),
                &joins,
                &[
                    "sh",
                    "-c",
                    "readlink /proc/self/ns/user /proc/self/ns/ipc /proc/self/ns/uts && \
                     cat /proc/sys/kernel/hostname",
                ],
            );
            match error {
                None => {
                    let output = result.unwrap();
                    assert!(output.status.success(), "{:?}", output);
                    let stdout = String::from_utf8(output.stdout).unwrap();
                    assert_eq!(stdout.lines().collect::<Vec<_>>(), expected);
                }
                Some(errno) => assert_eq!(result.unwrap_err().raw_os_error(), Some(errno)),
            }
        }
    }

    #[rstest]
    #[case::same_mappings(
        vec![id_mapping(0, 100000, 65536)],
        vec![id_mapping(0, 100000, 65536)],
        true
    )]
    #[case::other_uid_mappings(
        vec![id_mapping(0, 200000, 65536)],
        vec![id_mapping(0, 100000, 65536)],
        false
    )]
    #[case::other_gid_mappings(
        vec![id_mapping(0, 100000, 65536)],
        vec![id_mapping(0, 100000, 1000)],
        false
    )]
    #[case::no_mappings(vec![], vec![], false)]
    fn sandbox_user_namespace_checks_mappings(
        #[case] uids: Vec<LinuxIdMapping>,
        #[case] gids: Vec<LinuxIdMapping>,
        #[case] same: bool,
    ) {
        skip_if_not_root!();
        let root = tempfile::tempdir().unwrap();
        let namespace = SandboxUserNamespace::test_namespace(&root.path().join("sysfs"));
        assert_eq!(namespace.check_mappings(&uids, &gids).is_ok(), same);
    }

    #[rstest]
    #[case::uids_without_root(
        vec![id_mapping(1, 100000, 65536)],
        vec![id_mapping(0, 100000, 65536)]
    )]
    #[case::gids_without_root(
        vec![id_mapping(0, 100000, 65536)],
        vec![id_mapping(1, 100000, 65536)]
    )]
    #[case::empty_root_range(
        vec![id_mapping(0, 100000, 0)],
        vec![id_mapping(0, 100000, 65536)]
    )]
    fn sandbox_user_namespace_must_map_root(
        #[case] uids: Vec<LinuxIdMapping>,
        #[case] gids: Vec<LinuxIdMapping>,
    ) {
        let root = tempfile::tempdir().unwrap();
        let error = SandboxUserNamespace::create(
            Command::new("cat"),
            TEST_HOSTNAME,
            &uids,
            &gids,
            &root.path().join("sysfs"),
        )
        .unwrap_err();
        assert!(
            error.to_string().contains("must map UID and GID 0"),
            "{:?}",
            error
        );
    }

    #[rstest]
    #[case::read_only_sysfs("sysfs", &["nosuid", "noexec", "nodev", "ro"], true)]
    #[case::writable_sysfs("sysfs", &["nosuid", "noexec", "nodev", "rw"], false)]
    #[case::read_only_proc("proc", &["nosuid", "ro"], false)]
    fn bind_sysfs_copy_replaces_read_only_sysfs(
        #[case] typ: &str,
        #[case] options: &[&str],
        #[case] replaced: bool,
    ) {
        fn sys_mount(typ: &str, source: &Path, options: &[&str]) -> Mount {
            MountBuilder::default()
                .destination("/sys")
                .typ(typ)
                .source(source)
                .options(options.iter().map(|o| o.to_string()).collect::<Vec<_>>())
                .build()
                .unwrap()
        }
        let copy = Path::new("/run/sysfs-copy");
        let mut mounts = vec![sys_mount(typ, Path::new(typ), options)];
        bind_sysfs_copy(&mut mounts, copy);
        let expected = if replaced {
            sys_mount("bind", copy, &SANDBOX_SYSFS_OPTIONS)
        } else {
            sys_mount(typ, Path::new(typ), options)
        };
        assert_eq!(mounts, [expected]);
    }
}
