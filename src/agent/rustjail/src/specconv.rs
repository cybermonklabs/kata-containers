// Copyright (c) 2019 Ant Financial
//
// SPDX-License-Identifier: Apache-2.0
//

use oci_spec::runtime::Spec;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Debug, Default, Clone)]
pub struct CreateOpts {
    pub cgroup_name: String,
    pub use_systemd_cgroup: bool,
    pub no_pivot_root: bool,
    pub no_new_keyring: bool,
    pub spec: Option<Spec>,
    pub rootless_euid: bool,
    pub rootless_cgroup: bool,
    pub container_name: String,
    /// The spec's user namespace path names a user namespace that the caller
    /// prepared for the container: it has the spec's ID mappings already, and
    /// it owns the IPC, UTS and PID namespaces that the container joins.
    /// The container enters it before it joins or creates other namespaces.
    pub sandbox_user_namespace: bool,
}
