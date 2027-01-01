# VeriNest 形式化验证工作区（`qedup` v1.0 四空间）

本目录承载 VeriNest 跨 11 个生产 Rust crate 的机器检查形式化证明（`integration` `fe8841eb` 基线 **471/471 `own_L3`** / **469/471 `eff_L3`**，pin `d2edf4d9...`；PR A `9606bc50` 为 **474/474 `own_L3`** / **472/474 `eff_L3`**，**54/54** 单元，pin `24696705...`；**M3 PR-3a `#1346`（`6f837b4d`）为 491/491 `own_L3` / 489/491 `eff_L3`，56/56 单元，pin `7d7b950044fc068d642da45de49b57746e7c04d6636a699f4b4f5687db2525de`；Final Hotfix `#1362`（`11bbfb81`）保持 491/491 `own_L3` / 489/491 `eff_L3`，56/56 单元，pin `184a2dce63485af729d9e523d6fe190fbd7b2c80c8a6b2d3af26bf564e4d6c0f`；晋升前收尾 `#1364`（`31bbacea`）保持 491/491 `own_L3` / 489/491 `eff_L3`，56/56 单元，pin `f5361000983fb0844e0b0d941f679f349e91cfcca9b4f13832637bbfcd9eb398`；Phase 2.5 PR-11/PR-12（`bed0a93c` / `599f7eb6`）为 539/539 `own_L3` / 537/539 `eff_L3`，61/61 单元，pin `d75e4162461a6a5fb27df4d102d1223b401ed0c5716794872714409bc5962029`；PR-13 Wave 2（基线 `80f92440`）推进至 542/542 `own_L3` / 540/542 `eff_L3`（`456` unit + `75` prop + `11` model），62/62 单元，294/294 已验证根生产接线**；PR-16 收官（`037d7d42` 证明钉住 / `42d89b8c` 代码基线）推进至 **543/543 `own_L3` / 541/543 `eff_L3`**（`457` unit + `75` prop + `11` model），62/62 单元，295/295 已验证根生产接线，pin `5f1997a2de5c5840746a18ba3aa18ea880969c6a21c8989580a635d0e9076f57`；Phase B 热修（`a173221b`，Mode 1 Fork `PrepareVm` 自愈、`track_dirty_pages` 恢复与 Center `BatchedAuthority` 批关窗）保持 **543/543 `own_L3` / 541/543 `eff_L3`**、62/62 单元、12 条纯外部边界，pin **`e03a572069e63e9d059c539fc0d15fc330cf4256f1099338827a794890106d36`**；仅 `EndToEndTcbEnvelope` / `ReachabilityWitness` 的 2 条端到端包络/可达性见证定理显式继承 12 条经删除反证确认承重的纯外部边界；0 `sorry` / 0 `admit` / 0 `native_decide` / 0 未登记 `axiom` / 0 死绑定 `have _h`），涵盖 Mode 1 崩溃安全暂停/卸载/恢复、全部 7 个顶层 `sandbox_controller_core` 调度器 `CoreSteps`（21 条规约）、`LifecycleKernel` 有界收敛秩函数（`LC_BoundedConvergence`）、零瞬移 35 构造器 `SystemRefinement`、冷启动盘点完备性、12 指令崩溃续跑路由、跨服务容量/观察一致性、调度器静止无空转、空闲 `$0` 自动暂停（`HostService/IdlePolicy` 5 条）、单向 `center` 瘦代理单飞透明自动唤醒（`CenterService/AutoResume` 5 条）与滚动周期压缩（`CenterCore/LifecycleState` +3 条）、`TemplateSnapshotCreate` 与全新空壳预热池隔离（M2+B2 + PR-13 H-2 `decide_prewarm_startup_action_with_intent`）、冷启动未激活准备态回收（PR-13 `HostNode/Recovery` `classify_create_prepare_reclaim`）、跨层 `Promote` 与防 SyncJack 安全 Diff（M1）、多租户访问/防 SSRF/双层 Egress 防火墙 IR/非 root Jailer 策略（M4 `#1351`：`AccessGate` **14** 条唯一规约 + 唯一规范 `StateMachine.AuthorizedIff`、`NetworkPolicy` 10、`EgressFirewall` 11、`JailerPolicy` 6）、`External` 透明桥接等价（`ExternalBridgeEquiv`，**8** 条定理 + `tools/check_external_tcb.py` 含 `rust_const` 门禁，含无公理 `External/SandboxRuntime/FunsExternal.lean` 委托 `SandboxControllerCore`）、已验证根函数生产接线门禁（`tools/check_verified_roots_wired.py`，295/295）、`V9SystemCompositionMaster` 完备性门禁（`tools/check_v9_composition_complete.py`，覆盖全部 11 条 `Models/*.lean` 规约、21 条 `V9RefinementDispatcherContracts` 叶子及 `V9SystemCompositionMaster` 精确二元合取与展开校验，`--self-test` 15/15），以及含操作性 `Mode2Star` 多步隔离的 Mode 2 `branchd` 多分支隔离。使用根 [qedup.toml](../qedup.toml)（`schema_version = 2`，`rust_lean` + `pure_lean` 双栈）与独立 [lakefile.toml](lakefile.toml)，不破坏既有资产：历史 [SandboxModel/](https://github.com/VeriInfra-Lab/verinest/tree/archive/legacy-pre-qedup-20261227/SandboxModel) 与 `verification/` 归档已永久冻结在 Git 标签 `archive/legacy-pre-qedup-20261227` 中。

> [!NOTE]
> Route B 审计整改进度、各里程碑最新钉住清单 SHA-256 与实机 KVM 证据以 [docs/proof-coverage.md](../docs/proof-coverage.md) 为单一权威台账。

## 四空间结构

- `Models/`（`pure_lean`）：`LifecycleKernel`（8 条，含 `LC_BoundedConvergenceStep` / `LC_BoundedConvergence`）、`RestoreLineage`（3 条）。
- `Contracts/`（**12 条纯外部 OS/VMM/DB/加密原语 `@[qedup.boundary]` 类型化契约**，**0 条 Rust 代码占位边界**，零全局公理）：
  - `HostExecution/ScContracts.lean`：Mode 1 外部执行原语边界 `S-C1..S-C6`（6 条）；
  - `HostExecution/Mode2Contracts.lean`：Mode 2 Linux namespace 与 Btrfs COW 子卷隔离原语边界（2 条）；
  - `CenterStore/RedisBoundary.lean`、`ControllerService/SqliteBoundary.lean`：Redis CAS/AOF/`flock`（3 条）与 SQLite WAL ACID（1 条）。
- `Units/`（`rust_lean`）：真实 Rust → Charon → Aeneas → Lean 4 抽取证明，强制 `Contract.lean` 与 `Proof/` 分离，覆盖 11 个生产 crate：
  - V1 `CenterCore`（含 `Leaf`/`Transitions`/`ValidityProof`/`LifecycleState`；其中 `ValidityProof` 的 `check_center_bounds` 在已抽取路径上强制执行 `required_bytes ≤ 64 MiB`，而去重后的 `Bounds::required_block_bytes` / `CenterState::required_authority_bytes` 以及 `CenterState::pending_lifecycle` 对含活跃 fork pin 的父 `Destroy` 延迟派发门禁属于 `impl` 固有方法、不在 `qedup` 自由函数根抽取范围内，由 Rust 单元测试含 `populated_worst_case_state_fits_required_authority_bytes` 与 S4 参数一致性校验覆盖）、`CenterService/LifecycleDispatch`、`CenterService/AutoResume`（5 条）；
  - V2 `CenterStore`；
  - V3 `Protocol/Lifecycle`（含 M1 `Promote` 与 `PromoteDiff`）；
  - V4 `ControllerCore`（含 `CoreSteps` 21 条 / 7 个顶层调度器、`StateMachine` 15 条/`Promote` 7 条/`WorkflowEffects` 20 条/`AccessGate` 14 条唯一规约/`NetworkPolicy` 10 条等）；
  - V5/V8 `ControllerService`（含 `StartupInventory`/`CrashDispatch`/`DataDrain`/`LifecycleInbox` 稀疏 O(1) `source_work_rows_valid_iff`/`CoordinatorFlow` 含 `ConfigureNetwork(DenyAll)` 合并与 `is_freeze_vm` 批转换守卫等）；
  - V6 `SandboxRuntime`（含 `BundleIntegrity`/`RestoreLineage`/`StopIdentity`/`RetirementPlan` 含 `base_template_never_retired`/`TemplateRestore`/`EgressFirewall` 11 条/`JailerPolicy` 6 条）；
  - V9/宿主：`HostNode/Inventory`、`HostNode/PrewarmPool`（8 条，含 M2+B2 与 PR-13 H-2 `decide_prewarm_startup_action_with_intent`）、`HostNode/Recovery`（3 条，PR-13 `classify_create_prepare_reclaim` 五路完备与故障闭锁 + PR-16 `fork_network_reclaim_state_allowed_iff` 双向总体规约）、`HostService/Scheduler`（10 条）、`HostService/IdlePolicy`（5 条）；
  - Mode 2 `GuestService/BranchdAuth` 与 `GuestRuntime/BranchPath`。
- `Properties/`：跨模块系统总装与精化（`PauseContinueSafety`、`ResumeLineageSafety`、`MaterialRetentionSafety`、`HostRuntimeSafety`、`Mode2BranchdIsolationSafety`、`Properties/Mode2Operational.lean`、`Properties/ExternalBridgeEquiv.lean`、`CrossServiceLiveness`、`SystemRefinement`（零瞬移 35 构造器）、`SystemCompositionV9`（无重复重组为 `V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment` 两大安全类，由 `tools/check_v9_composition_complete.py` 验证 0 重复 / 0 重叠 / 0 孤儿且覆盖全部 11 条 `Models/*.lean` 规约与 21 条 `V9RefinementDispatcherContracts` 叶子）、无幽灵字段 12/12 反证 `EndToEndTcbEnvelope` 与闭环见证 `Properties/ReachabilityWitness.lean`）。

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
