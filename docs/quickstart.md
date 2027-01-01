# VeriNest 5 分钟快速上手

[文档目录](README.md) · [系统架构](ARCHITECTURE.md) · [模块合同](module-contracts.md) · [DeltaBox 扩展合同](module-contracts-deltabox.md)

本页介绍如何使用 `sdk/python/` 中的 `verinest` Python SDK（纯标准库零重依赖）、统一命令行工具、本地部署运维助手及原生 stdio MCP 服务器接入 VeriNest（`sandproof-center` + `sandproof-host` + 独立 Redis）。

> 状态说明：本 SDK、CLI、运维助手与 stdio MCP 服务器已通过本地单元测试（macOS/Linux），并在 Linux/KVM + XFS `prjquota` 实机上完成 `verinest doctor` → `verinest up`（1-slot/1-lane）→ `create`/`exec`/`write`/`pause` → 管理面 `SIGKILL` 重启 → `resume`（0 B 丢数据且 guest 进程存活）→ `verinest mcp` stdio 调用 → `verinest down` 零残留验证；完整正式晋升验收仍以 [系统验收清单](testing-plan.md) 为准。在 macOS 上可通过 `--url` / `VERINEST_URL` 远程连接运行在 Linux/KVM 宿主机上的 `sandproof-center`。

## 1. 安装

需要 Python `>=3.11`。核心 SDK 与 MCP 服务器仅依赖 Python 标准库（无第三方重依赖）：

```sh
pip install -e sdk/python
# 可选：若需要同时安装固定版本的 E2B 兼容 SDK
pip install -e 'sdk/python[e2b]'
```

验证安装：

```sh
verinest --help
```

## 2. 环境自检（`verinest doctor`）

在部署前检查宿主机 KVM（`/dev/kvm`）、cgroup v2、XFS `prjquota`、必需二进制、`openssl` 以及 Firecracker Jailer UNIX 套接字 `sun_path <= 108` 字节预算：

```sh
verinest doctor
# 指定自定义状态目录或 chroot_base 检查字节预算：
verinest doctor --chroot-base /var/lib/sandproof-host/capture/v
```

当工作目录较深导致最长路径 `<chroot_base>/firecracker/vm-<16hex>-18446744073709551615/root/api.socket` 达到或超过 `108` 字节（Linux `sockaddr_un.sun_path` 上限含尾部 NUL）时，`verinest init` 会自动分配短路径别名 `/run/vn/<4-char>`（root Linux 下优先 `mount --bind`，否则使用符号链接），确保套接字路径预算静态通过。

### 存储后端最佳实践：原生 NVMe XFS 与 `ext4` 回环 XFS

`sandproof-host` 依赖 XFS `prjquota`（工程配额）与 `reflink` 克隆。不同底层存储拓扑的配置建议如下：

1. **原生 NVMe / 块设备 XFS（推荐生产部署）**
   直接将独立分区或 NVMe 块设备格式化为 XFS 并带 `prjquota` 挂载，可获得单层页缓存、原生 `reflink` 克隆与最低 `fsync` 延迟：

   ```sh
   sudo mkfs.xfs /dev/nvme0n1p1
   sudo mkdir -p /var/lib/verinest
   sudo mount -o prjquota /dev/nvme0n1p1 /var/lib/verinest
   ```

2. **`ext4` 宿主机上的回环（Loopback）XFS（必须开启 `losetup --direct-io=on`）**
   若宿主机根文件系统为 `ext4` 等非 XFS 文件系统、需通过磁盘镜像挂载回环 XFS，创建或关联 `/dev/loopN` 时**必须开启 `--direct-io=on`** 并带 `-o prjquota` 挂载 XFS。否则 loop 设备会经过“XFS 页缓存 + 底层 `ext4` 页缓存”双重缓冲，显著增加内存占用并在快照/落盘密集时引发 `fsync` 长尾卡顿：

   ```sh
   # 创建稀疏镜像并格式化为 XFS
   truncate -s 64G /var/lib/verinest-xfs.img
   mkfs.xfs /var/lib/verinest-xfs.img

   # 关联 loop 设备时显式启用 --direct-io=on，再以 prjquota 挂载
   LOOP_DEV=$(sudo losetup -f --show --direct-io=on /var/lib/verinest-xfs.img)
   sudo mkdir -p /var/lib/verinest
   sudo mount -o prjquota "$LOOP_DEV" /var/lib/verinest

   # 若 /dev/loopN 已挂载但未开启 direct-io，可直接在线开启：
   sudo losetup --direct-io=on /dev/loopN
   ```

3. **使用 `verinest doctor` 核验**
   运行 `verinest doctor --data-dir /var/lib/verinest`（或指定状态目录）会同时检查 `xfs_prjquota` 与 `loop_direct_io`：当检测到 XFS 位于 `/dev/loopN` 上时，自动读取 `/sys/block/loopN/loop/dio`——值为 `1` 时报告 `[PASS]`，为 `0` 或不可读时报告 `[WARN]` 并提示 `losetup --direct-io=on` 修复命令。

## 3. 初始化与启动（`verinest init` / `verinest up`）

在具备 Linux/KVM、Firecracker、Jailer、Redis 以及已编译 `sandproof-center` / `sandproof-host` 二进制的宿主机上，可使用一条命令完成初始化与启动（`--data-dir` 与 `--state-dir` 等价，且同时支持放在子命令之前或之后）：

```sh
# 一步完成初始化并启动（自动分配非 root 的 center/redis UID，默认优先识别
# sandproof-center/sandproof-redis，否则回退为 64001/64002；自动生成 365 天本地
# mTLS CA/叶子证书、以 0o400 暂存不可变模板镜像、以 0o500 暂存私有服务二进制、
# 生成严格匹配 deny_unknown_fields 的 host.json/center.json/redis.conf，
# 并轮询 GET /sandproof/readyz 等待节点、执行槽与模板缓存就绪）：
sudo verinest up --data-dir /var/lib/verinest \
  --template /path/to/template-dir \
  --slots 2 \
  --inbox-sessions 4 \
  --operations-per-sandbox 32 \
  --max-transfers-per-vm 16 \
  --vcpu 1 \
  --memory-mib 512

# 或先显式初始化再启动（也可分别用 --kernel / --rootfs、--center-uid / --redis-uid 指定）：
sudo verinest init --data-dir /var/lib/verinest \
  --kernel /path/to/vmlinux \
  --rootfs /path/to/rootfs.ext4 \
  --slots 2 \
  --memory-mib 512
sudo verinest up --data-dir /var/lib/verinest

# 查看进程状态与 /sandproof/readyz 实时资源余量
verinest status --data-dir /var/lib/verinest
```

如需平滑轮换本地 mTLS 叶子证书（保留旧证书双 pin 过渡窗口）：

```sh
sudo verinest tls renew --data-dir /var/lib/verinest
# 确认 peer 重载完成后收紧为单 pin：
sudo verinest tls renew --data-dir /var/lib/verinest --finalize
```

## 4. 三种使用方式

`verinest` CLI 会优先读取 `--url` / `--api-key`，其次环境变量 `VERINEST_URL` / `VERINEST_API_KEY`（向下兼容 `CERTIBOX_*` / `SANDPROOF_*`），最后自动读取 `<state-dir>/run/deployment.json` 与 `api.key`。

### 方式 A：统一命令行（CLI）

```sh
SB=$(verinest create --template base)
verinest write "$SB" /workspace/note.txt --data "hello verinest"
verinest exec "$SB" -- cat /workspace/note.txt
verinest ls
```

### 方式 B：Python SDK（Mode 1 持久化生命周期 & Mode 2 推测分支）

```python
from verinest import VeriNestClient

client = VeriNestClient(
    base_url="http://127.0.0.1:3000",
    api_key=open("/var/lib/verinest/run/api.key").read().strip(),
)

# 1. 就绪探测（PR 1 /sandproof/readyz 合同）
ready = client.readyz()
assert ready.ready

# 2. Mode 1：创建 -> 执行 -> 暂停 -> 恢复 -> 销毁
#    SDK 自动维护 (window, sequence) 与 expected_version，
#    仅对 503 与 429(request_admission_limit) 做同键幂等重试，
#    对 429(capacity_exhausted) 立即抛出 VeriNestCapacityError。
with client.create(template="base") as sb:
    sb.write_file("/workspace/state.txt", "before-pause\n")
    res = sb.exec("cat /workspace/state.txt")
    assert res.stdout == "before-pause\n"

    sb.pause()   # POST /sandproof/lifecycle/sessions/{id}/unload + 轮询至 unloaded
    sb.resume()  # POST /sandproof/lifecycle/sessions/{id}/resume + 刷新 envdAccessToken

    assert sb.read_file("/workspace/state.txt") == "before-pause\n"

    # 3. Mode 2（需服务端启用 branching 扩展，未启用时抛出 VeriNestUnsupportedError）
    with sb.speculate(count=3, checkpoint="default") as batch:
        results = [b.exec("pytest -q") for b in batch]
        winner = next(b for b, r in zip(batch, results) if r.exit_code == 0)
        batch.promote(winner)  # 保留胜出分支，自动关闭其余失败分支
```

### 方式 C：接入智能体（原生 stdio MCP 服务器）

将 `verinest mcp` 注册为标准 stdio MCP 服务器（支持 `initialize`、`tools/list`、`tools/call`、`ping`，提供 `sandbox_create`、`sandbox_exec`、`sandbox_read_file`、`sandbox_write_file`、`sandbox_pause`、`sandbox_resume`、`sandbox_destroy`、`sandbox_status`、`sandbox_branch_speculate`、`sandbox_promote`、`verinest_promote` 共 11 个工具，并支持缺省/命名沙箱自动复用；其中 `sandbox_create` 支持传入 `idle_timeout_s`、`on_timeout` 与 `auto_resume` 配置空闲策略）：

```sh
export VERINEST_API_KEY="$(cat /var/lib/verinest/run/api.key)"
agy mcp add --env "VERINEST_URL=http://127.0.0.1:3000" --env "VERINEST_API_KEY=$VERINEST_API_KEY" verinest -- verinest mcp
```

## 5. 空闲 `$0` 安全自动暂停与透明自动恢复（M3）

当沙箱进入空闲且无活跃数据租约时，可按 `idle_policy` 自动卸载至 `$0` 持久化状态，并在后续用户数据请求到达时由网关通过 singleflight 透明唤醒恢复（仅占用 1 次 `Resume`）。

### Python SDK 用法

```python
with client.create(
    template="base",
    idle_timeout_s=30,
    on_timeout="pause",
    auto_resume=True,
) as sb:
    sb.write_file("/workspace/work.txt", "before-idle\n")
    # 空闲超过 30s 后自动暂停（Unloaded）；下一次 exec()/read_file()/write_file()
    # 会触发网关单飞唤醒（singleflight），若同时有并发请求则仅唤醒一次并聚合等待。
    # 唤醒期间的瞬时 503 Retry-After 会由 SDK 按有界退避策略自动重试；
    # 恢复成功后响应头会自动带回 X-VeriNest-Lifecycle-Version 与 X-VeriNest-Access-Token，
    # SDK 透明同步本地版本与访问令牌。
    assert sb.read_file("/workspace/work.txt") == "before-idle\n"
    res = sb.exec("echo resumed-ok")
    assert res.exit_code == 0
```

> 说明：`GET /health` 探活不会唤醒已暂停（`Unloaded`）的沙箱；当 `auto_resume=False` 时，已暂停沙箱的数据请求会直接被拒绝，需显式调用 `sb.resume()`。此外，在 `pause()` 之后通过 `create()` 返回的 `Sandbox` 句柄（保留了访问令牌）可直接触发透明自动恢复；若通过 `client.connect()` 或 `verinest exec` 重新接入已处于 `unloaded` 状态的沙箱，则因 `GET /sandboxes/{id}` 不回传 `idle_policy`，需先显式执行 `resume()`。

### CLI 与部署参数

```sh
# 创建带空闲自动暂停与透明唤醒的沙箱
verinest create --template base --idle-timeout-s 30 --on-timeout pause --auto-resume

# 显式关闭自动唤醒（暂停后需手动 verinest resume）
verinest create --template base --idle-timeout-s 30 --on-timeout pause --no-auto-resume

# 面向长生命周期高频自动暂停/恢复的部署，初始化时调高单沙箱操作槽位上限：
# Center 默认启用 Scheme 2 能力门控（host_supports_cycle_compaction=false，因 Host
# 尚未单边压缩历史周期，Center 不会跳过 Host 槽位上限）；传入 --operations-per-sandbox 32
# 可连续支持 14 轮完整空闲自动暂停/恢复（外加末次 Unload 与 Destroy，共 31 个操作，保留最后 1 个 Destroy 槽位）。
# 注意：Center 权威状态与 Host inbox 均受 16 MiB 字节上限约束（例如 --inbox-sessions 4
# 时上限为 45，超限会在 init/up 阶段立即 fail-fast 报错），且同时动态联动 SQLite/WAL/SHM
# 与 cleanup_reserve_bytes 预算；--max-transfers-per-vm 默认为 16（可按需调整并发传输上限）。
sudo verinest init --data-dir /var/lib/verinest \
  --operations-per-sandbox 32 \
  --max-transfers-per-vm 16
```

### 验证层级说明

- **模型/证明与无 KVM 集成测试**：Lean 4 形式化证明及 `sandproof-center-service` 并发/故障集成测试（如 `m3_auto_resume_concurrency`）已验证 singleflight 唤醒、周期压缩与 `Destroy` CAS 竞争路径（不替代真实 KVM）。
- **Linux/KVM 实机验收**：真实 Linux/KVM 宿主机上的 M3 端到端空闲自动暂停与透明自动恢复验收需在目标 KVM 环境实际执行后确认（本文不提前宣称 M3 KVM 实机已通过）。

## 6. 验证故障恢复：Pause → SIGKILL → Resume

验证“暂停/卸载后即便管理进程被 `SIGKILL` 强杀并重启，恢复后内存进程与磁盘数据均不丢失”：

```sh
# 1. 创建沙箱并启动常驻内存进程 + 写入磁盘文件
SB=$(verinest create --template base)
verinest exec "$SB" -- sh -c 'echo "persist-ok" > /tmp/marker && sleep 600 &'

# 2. 持久卸载（快照完整 RAM 与磁盘并等待 phase=unloaded）
verinest pause "$SB"

# 3. 模拟管理面崩溃：SIGKILL 终止 center/host 后重新拉起
sudo verinest down --data-dir /var/lib/verinest --force --keep-alias
sudo verinest up --data-dir /var/lib/verinest

# 4. 恢复并校验内存进程与磁盘文件完好
verinest resume "$SB"
verinest read "$SB" /tmp/marker
verinest exec "$SB" -- pgrep -a sleep

# 5. 清理沙箱
verinest destroy "$SB"
```

## 7. 日志查看与零残留停止（`verinest down`）

```sh
verinest logs --data-dir /var/lib/verinest --service all --tail 100
sudo verinest down --data-dir /var/lib/verinest
```

`verinest down` 按 `center → host → redis` 顺序终止已登记进程、卸载或删除 `/run/vn/<4-char>` 短路径别名、清理已配置 `cgroup_parent` 下的空 VM 子 cgroup，并执行零残留核验（含进程、别名与残留子 cgroup 检查）。
