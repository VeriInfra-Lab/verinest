-- Repository-level concrete external function definitions for `sandbox_runtime`.
-- Axiom-free definitions delegating cross-crate `sandbox_controller_core` items directly
-- to their real Aeneas-extracted definitions in `Extracted.SandboxControllerCore`.
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs
import Extracted.SandboxRuntime.Types
open Aeneas Aeneas.Std Result ControlFlow Error
open Extracted.SandboxRuntime

set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

private def toCoreIpv4Cidr
    (c : sandbox_controller_core.model.Ipv4Cidr) :
    Extracted.SandboxControllerCore.model.Ipv4Cidr :=
  { network := c.network, prefix_length := c.prefix_length }

private def fromCoreIpv4Cidr
    (c : Extracted.SandboxControllerCore.model.Ipv4Cidr) :
    sandbox_controller_core.model.Ipv4Cidr :=
  { network := c.network, prefix_length := c.prefix_length }

@[rust_fun
  "sandbox_controller_core::model::{sandbox_controller_core::model::Ipv4Cidr}::contains"]
def sandbox_controller_core.model.Ipv4Cidr.contains
  (self : sandbox_controller_core.model.Ipv4Cidr) (address : Std.U32) : Result Bool :=
  Extracted.SandboxControllerCore.model.Ipv4Cidr.contains (toCoreIpv4Cidr self) address

@[rust_const "sandbox_controller_core::network::PLATFORM_DENY_IPV4"]
def sandbox_controller_core.network.PLATFORM_DENY_IPV4
  : Result (Slice sandbox_controller_core.model.Ipv4Cidr) :=
  let src := Extracted.SandboxControllerCore.network.PLATFORM_DENY_IPV4
  ok (Slice.from (src.val.map fromCoreIpv4Cidr) (by simpa using src.property))

@[rust_fun "sandbox_controller_core::network::platform_protected_ipv4"]
def sandbox_controller_core.network.platform_protected_ipv4
  (address : Std.U32) : Result Bool :=
  Extracted.SandboxControllerCore.network.platform_protected_ipv4 address
