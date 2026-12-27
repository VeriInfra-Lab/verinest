# VeriNest 形式化验证工作区（`qedup` v1.0 四空间）

本目录承载 VeriNest 跨 11 个生产 Rust crate 的机器检查形式化证明（`integration` `fe8841eb` 基线 **471/471 `own_L3`** / **469/471 `eff_L3`**，pin `d2edf4d9...`；PR A `9606bc50` 为 **474/474 `own_L3`**，**472/474 `eff_L3`**，**54/54** 单元，pin `246967052ce6f9451a00cc6925acc01295a5d1a3ec8632620c1cc14c0b25f47d`；仅 `EndToEndTcbEnvelope` / `ReachabilityWitness` 的 2 条端到端包络/可达性见证定理显式继承 12 条经删除反证确认承重的纯外部边界；0 `sorry` / 0 `admit` / 0 `native_decide` / 0 未登记 `axiom` / 0 死绑定 `have _h`），涵盖 Mode 1 崩溃安全暂停/卸载/恢复、全部 7 个顶层 `sandbox_controller_core` 调度器 `CoreSteps`（21 条规约）、`LifecycleKernel` 有界收敛秩函数（`LC_BoundedConvergence`）、零瞬移 35 构造器 `SystemRefinement`、冷启动盘点完备性、12 指令崩溃续跑路由、跨服务容量/观察一致性、调度器静止无空转、`TemplateSnapshotCreate` 与全新空壳预热池隔离（M2+B2）、跨层 `Promote` 与防 SyncJack 安全 Diff（M1）、多租户访问/防 SSRF/双层 Egress 防火墙 IR/非 root Jailer 策略（M4 `#1351`：`AccessGate` **14** 条唯一规约 + 唯一规范 `StateMachine.AuthorizedIff`、`NetworkPolicy` 10、`EgressFirewall` 11、`JailerPolicy` 6）、`External` 透明桥接等价（`ExternalBridgeEquiv`，**8** 条定理 + `tools/check_external_tcb.py` 含 `rust_const` 门禁，含无公理 `External/SandboxRuntime/FunsExternal.lean` 委托 `SandboxControllerCore`）、已验证根函数生产接线门禁（`tools/check_verified_roots_wired.py`），以及含操作性 `Mode2Star` 多步隔离的 Mode 2 `branchd` 多分支隔离。使用根 [qedup.toml](../qedup.toml)（`schema_version = 2`，`rust_lean` + `pure_lean` 双栈）与独立 [lakefile.toml](lakefile.toml)，不破坏既有资产：历史 [SandboxModel/](https://github.com/VeriInfra-Lab/verinest/tree/archive/legacy-pre-qedup-20261227/SandboxModel) 与 `verification/` 归档已永久冻结在 Git 标签 `archive/legacy-pre-qedup-20261227` 中。

> [!NOTE]
> Route B 审计整改进度、各里程碑最新钉住清单 SHA-256 与实机 KVM 证据以 [docs/proof-coverage.md](../docs/proof-coverage.md) 为单一权威台账。

## 四空间结构

- `Models/`（`pure_lean`）：`LifecycleKernel`（8 条，含 `LC_BoundedConvergenceStep` / `LC_BoundedConvergence`）、`RestoreLineage`（3 条）。
- `Contracts/`（**12 条纯外部 OS/VMM/DB/加密原语 `@[qedup.boundary]` 类型化契约**，**0 条 Rust 代码占位边界**，零全局公理）：
  - `HostExecution/ScContracts.lean`：Mode 1 外部执行原语边界 `S-C1..S-C6`（6 条）；
  - `HostExecution/Mode2Contracts.lean`：Mode 2 Linux namespace 与 Btrfs COW 子卷隔离原语边界（2 条）；
  - `CenterStore/RedisBoundary.lean`、`ControllerService/SqliteBoundary.lean`：Redis CAS/AOF/`flock`（3 条）与 SQLite WAL ACID（1 条）。
- `Units/`（`rust_lean`）：真实 Rust → Charon → Aeneas → Lean 4 抽取证明，强制 `Contract.lean` 与 `Proof/` 分离，覆盖 11 个生产 crate：
  - V1 `CenterCore`、`CenterService/LifecycleDispatch`；
  - V2 `CenterStore`；
  - V3 `Protocol/Lifecycle`（含 M1 `Promote` 与 `PromoteDiff`）；
  - V4 `ControllerCore`（含 `CoreSteps` 21 条 / 7 个顶层调度器、`StateMachine` 15 条/`Promote` 7 条/`WorkflowEffects` 20 条/`AccessGate` 14 条唯一规约/`NetworkPolicy` 10 条等）；
  - V5/V8 `ControllerService`（含 `StartupInventory`/`CrashDispatch`/`DataDrain`/`LifecycleInbox`/`CoordinatorFlow` 等）；
  - V6 `SandboxRuntime`（含 `BundleIntegrity`/`RestoreLineage`/`StopIdentity`/`RetirementPlan` 含 `base_template_never_retired`/`TemplateRestore`/`EgressFirewall` 11 条/`JailerPolicy` 6 条）；
  - V9/宿主：`HostNode/Inventory`、`HostNode/PrewarmPool`（7 条，M2+B2 新增）、`HostService/Scheduler`（10 条）；
  - Mode 2 `GuestService/BranchdAuth` 与 `GuestRuntime/BranchPath`。
- `Properties/`：跨模块系统总装与精化（`PauseContinueSafety`、`ResumeLineageSafety`、`MaterialRetentionSafety`、`HostRuntimeSafety`、`Mode2BranchdIsolationSafety`、`CrossServiceLiveness`、`SystemRefinement`（零瞬移 35 构造器）、`SystemCompositionV9`（无重复重组为 `V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment` 两大安全类）与无幽灵字段 12/12 反证 `EndToEndTcbEnvelope`）。

## 在证明机（`ning`）上运行验证

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$HOME/.cargo/bin:/home/ning/sandproof-proof-337.eZkayQFZ/transfer/tool-binaries:$PATH"
export QEDUP_LEAN_LIB="/data2/qedup-bench/eval/sandproof-deps/qedup-lean-431"
export CARGO_HOME="/data2/qedup-bench/.cargo"
export CARGO_TARGET_DIR="/data2/sandproof/cache/shared-target"

qedup sync --json
qedup verify --full --pin --base origin/integration --json
qedup bounds --json
```
