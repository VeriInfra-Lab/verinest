# 统一 Firecracker v1.16.1 与零补丁 Linux 6.1.176 内核

本页记录 [Issue #1349](https://github.com/VeriInfra-Lab/verinest/issues/1349) 的统一内核方案：将 Mode 1 与 Mode 2 统一到同一套 **Firecracker `v1.16.1`** 与同一份**零补丁官方主线 `linux-6.1.176` 非压缩 `vmlinux`**（内置 `CONFIG_BTRFS_FS=y`），取消 Mode 2 对独立 QEMU-KVM 与 Ubuntu 6.8 内核的依赖。不改动已证明 Rust 核心或 TCB 契约。

## 设计与固定输入

- **零 C 代码补丁**：直接使用官方未修改主线源码包 `linux-6.1.176.tar.xz`，无 `.ko` 可加载模块（`# CONFIG_MODULES is not set`），Mode 2 无需 initrd。
- **固定哈希与参考产物**（不将内核二进制提交入仓）：

| 项目 | 路径 / 来源 | SHA-256 / 元数据 |
|---|---|---|
| 主线源码包 | `linux-6.1.176.tar.xz` (`cdn.kernel.org`) | `aa19772dba40e9737356c00d0671cdedbe26cc895eff062868f0a1f688ae44f6` |
| 基线 Firecracker 内核（只读参考） | `msra:/mnt/data2tb/ning/perf-opt/m2-guest-fixture/vmlinux`（与 `sandproof-1026/guest-inputs/vmlinux` 相同） | `b20af7585283b051f16f6ece46e7064165054efe112c4ab0e26a06ff8ebe9da4`（44,649,272 B，Linux/x86 `6.1.176`，Ubuntu GCC 13.3.0） |
| 统一参考 `vmlinux` | `msra:/mnt/data2tb/ning/perf-opt/unified-firecracker-6.1.176-btrfs/vmlinux` | `2b5a7cfa8ba7896ae23561144d94ffc0af44c259a6eed0c6b771439f624bf559`（45,682,312 B，`root:root 0444`，`BuildID[sha1]=bb0f33377164297a829348bb1c5b3216d7fd4dec`，Debian GCC `14.2.0-19` / GNU ld `2.44` / `PAHOLE_VERSION=0`） |
| 统一内核配置 | `msra:/mnt/data2tb/ning/perf-opt/unified-firecracker-6.1.176-btrfs/vmlinux.config` | 3,592 行；与参考 `vmlinux` 内嵌 `IKCONFIG` 逐字节一致 |
| Firecracker VMM | `msra:/mnt/data2tb/ning/sandproof-1026/guest-inputs/firecracker` | `Firecracker v1.16.1`（3,527,456 B） |

## Kconfig 片段与基线差异

可复现配置片段见 [firecracker-6.1.176-btrfs.config.fragment](../deploy/kernel/firecracker-6.1.176-btrfs.config.fragment)（61 条有效配置行已全部核对命中参考 `vmlinux.config`，缺失为 0）。相对基线 Firecracker `6.1.176` `IKCONFIG`，完整 `unified diff` 共 51 行，实质变化如下：

- **显式新增 3 项标准主线选项**：`CONFIG_BTRFS_FS=y`、`CONFIG_BTRFS_FS_POSIX_ACL=y`、`CONFIG_CRYPTO_CRC32C_INTEL=y`（Btrfs 调试/自检开关全部保持 `not set`）。
- **Kconfig 自动拉起 5 项主线依赖**：`CONFIG_XOR_BLOCKS=y`、`CONFIG_CRYPTO_BLAKE2B=y`、`CONFIG_RAID6_PQ=y`、`CONFIG_RAID6_PQ_BENCHMARK=y`、`CONFIG_ZSTD_COMPRESS=y`（Btrfs 直接使用 `lib/zstd`，`# CONFIG_CRYPTO_ZSTD is not set`）。
- **基线已启用且共同依赖的关键项**：`CONFIG_IKCONFIG=y`、`CONFIG_IKCONFIG_PROC=y`、`# CONFIG_MODULES is not set`、`CONFIG_OVERLAY_FS=y`、`CONFIG_EXT4_FS=y`、`CONFIG_SQUASHFS=y`、`CONFIG_TMPFS_POSIX_ACL=y`、`CONFIG_TMPFS_XATTR=y`、`CONFIG_DEVTMPFS_MOUNT=y`、`CONFIG_BLK_DEV_LOOP=y`、`CONFIG_NAMESPACES=y`、`CONFIG_UTS_NS=y`、`CONFIG_IPC_NS=y`、`CONFIG_USER_NS=y`、`CONFIG_PID_NS=y`、`CONFIG_NET_NS=y`、`CONFIG_CGROUPS=y`、`CONFIG_SECCOMP_FILTER=y`、`CONFIG_VETH=y`、`CONFIG_BRIDGE=y`、`CONFIG_VIRTIO_{BLK,NET,VSOCKETS,CONSOLE,MMIO,PCI}=y`。
- **随未打补丁主线 `olddefconfig` 移除的 5 项基线补丁/新版本符号**：`CONFIG_SYSGENID`、`CONFIG_PTP_1588_CLOCK_VMCLOCK`、`CONFIG_AMAZON_DRIVER_UPDATES`、`CONFIG_CRYPTO_JITTERENTROPY_OSR`、`CONFIG_DMA_PAGE_TOUCHING`；另有编译器/binutils 版本字段及 `CONFIG_CC_HAS_KASAN_SW_TAGS=y` 随 Debian GCC `14.2.0-19` 工具链变化。

## 可复现构建

构建脚本为 [build-unified-vmlinux.sh](../scripts/build-unified-vmlinux.sh)，默认校验官方源码包 SHA-256 及参考 `vmlinux` SHA-256：

```bash
scripts/build-unified-vmlinux.sh \
  --base-vmlinux /path/to/baseline-firecracker-6.1.176-vmlinux \
  --output-dir ./out-unified-vmlinux
```

可选参数：

- `--base-config PATH`：直接传入基线 `.config`（与 `--base-vmlinux` 二选一）。
- `--tarball PATH`：复用离线下载的 `linux-6.1.176.tar.xz`（仍强制校验 SHA-256）。
- `--allow-different-vmlinux-sha256`：在其他 GCC/binutils 工具链或构建时间戳下重编时，将产物 SHA-256 差异降级为警告（源码包哈希校验始终严格执行）。

说明：本次 PR 仅核验了脚本语法（`bash -n`）、`--help` 与片段逐行匹配；因 `msra` 宿主机未安装 `bison`/`flex`，未在本次任务中从头重编 `linux-6.1.176`。如需复现完全一致的二进制 SHA-256，需匹配参考构建工具链（Debian GCC `14.2.0-19`、GNU ld `2.44`、`PAHOLE_VERSION=0`）。

## 冒烟验证（本次 `msra` 实跑）

隔离冒烟脚本为 [smoke-unified-firecracker.sh](../scripts/smoke-unified-firecracker.sh)。脚本在临时目录内用静态 `busybox` 与宿主 `btrfs` 动态库构造一次性 64 MiB `rootfs.ext4`（无 initrd、无 `.ko`）与 128 MiB `btrfs.img`，同时校验：

1. 内核 SHA-256、Firecracker 版本、客机 `uname -r` 与 `/proc/config.gz` 关键项；
2. **Mode 2**：客机挂载 `/dev/vdb`（Btrfs），创建 `base` 与 4 个并发/独立子卷快照 `branch-1..4`，核验读写删隔离、`subvolume list` 计数（5）、删除与卸载；
3. **Mode 1**：开启 `track_dirty_pages: true`，写入 1 MiB RAM 标记并启动心跳进程，依次执行 `Full` 快照 → 增量写入 512 KiB 标记 → `Diff` 快照 → `SIGKILL` VMM → 校验稀疏脏页字节数并合并至 `Full` 底图 → 新 Firecracker 进程加载 `Diff` 快照并核验 0 B 丢失及同一客机 PID 存活。

执行命令与实际输出（2026-12-27，通过 `ssh msra 'sudo -n bash -s ...' < scripts/smoke-unified-firecracker.sh` 运行，结束后临时目录与进程均已核验清零）：

```text
OK vmlinux sha256: 2b5a7cfa8ba7896ae23561144d94ffc0af44c259a6eed0c6b771439f624bf559
OK firecracker version: Firecracker v1.16.1
OK guest_kernel=6.1.176 kconfig=PASS
OK mode2_btrfs subvols_exercised=5 seed_sha256=4d8b107ae93a05cedd0223dbfca47c71795686802b616e031c3c695865b4c42d
OK mode1_snapshots full_bytes=268435456 diff_dirty_bytes=2842624 merged_copied=2842624
OK mode1_restore_zero_loss pid=338 ram_sha256=180653df076b7cdd6593f8e8660471ca99236f562f8d649abcfe2992f354b805 diff_sha256=a579d9d1e2bdf97a6c23c61b9434758e598604e48da0094a553914396d441c01 alive=yes
OK unified Firecracker Mode 1 + Mode 2 smoke PASSED
```

说明：本次冒烟验证只覆盖隔离微虚机内 Btrfs 子卷生命周期与 Firecracker `Full`+`Diff` 快照恢复；未在此脚本中启动 `sandproof-branchd`、`sandproof-center`、`sandproof-host` 或 Redis。

## 历史记录：Issue #1349 实测结果

以下数据引自 [Issue #1349 评论](https://github.com/VeriInfra-Lab/verinest/issues/1349#issuecomment-8086889557)（历史实测，非本次冒烟脚本重跑）：

- **Mode 1 同内核控制面 `SIGKILL` 回归（6/6 通过，0 B 丢失，0/0 泄漏）**：
  - Post-Pause 连续 3 轮全量+增量三进程同步 `SIGKILL`（`center+host+redis`）：3/3 PASS，4 MiB RAM + SQLite WAL 0 B 丢失，客机同 PID（`647 → 647 → 647`），冷重启均值 `0.34 s`；
  - Mid-Pause 随机三杀：2/2 PASS（`t=0.23 s` `fail_live_running` 与 `t=1.91 s` `committed_resumed`）；
  - Running 突发三杀：1/1 PASS（PID `647` 存活，重启 `0.40 s`）。
- **Mode 2 纯 Firecracker `v1.16.1` 基准**（官方 `SWE-bench Verified` `pytest-5262`，446 文件仓库，16-vCPU 单微虚机）：

| 模式与并发规模 | 扇出 | 回滚 P50 | 总耗时 | 吞吐 (rpm) | 清理 | Firecracker 宿主机物理内存 | 客机分支 PSS | 恢复率 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Mode A（纯代码）G=4 | 12.1 ms | 12.5 ms | 1.27 s | 173–189 | 9.5 ms | 472 MiB | 7.1 MiB | 4/4 |
| Mode A（纯代码）G=16 | 46.7 ms | 19.6 ms | 1.97 s | 474–487 | 28.1 ms | 955 MiB | 10.6 MiB | 16/16 |
| Mode A（纯代码）G=64 | 219.5 ms | 25.6 ms | 8.67 s | 442.9 | 93.9 ms | 1,107 MiB（17.3 MiB/r） | 19.5 MiB | 64/64 |
| Mode B（OS 副作用）G=4 | 12.8 ms | 14.7 ms | 1.15 s | 206–209 | 8.8 ms | 500 MiB | 7.4 MiB | 4/4（`git` 0/4） |
| Mode B（OS 副作用）G=16 | 47.3 ms | 33.7 ms | 1.46 s | 597–660 | 27.0 ms | 1,096 MiB | 10.7 MiB | 16/16（`git` 0/16） |
| Mode B（OS 副作用）G=64 | 222.5 ms | 24.9 ms | 5.94 s | 646.3 | 90.5 ms | 1,291 MiB（20.2 MiB/r） | 19.6 MiB | 64/64（`git` 0/64） |
