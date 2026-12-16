# 经典影子与随机测量

[English](README.md) · [规划 #1](https://github.com/quantum-atlas-ai/QatlibClassicalShadows/issues/1) · [台账 #24](https://github.com/quantum-atlas-ai/QatlibClassicalShadows/issues/24) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

本仓研究经典影子估计、砖墙电路与随机测量。 [论文索引](metadata/papers.json)有 12 条登记。部分论文只覆盖选定结论，范围与缺口见各篇记录。

新增形式化只面向原始研究论文。综述、调查文章、教程、讲义和教科书用于查找原始出处，保留引用和历史记录，不作为新的形式化目标。

各领域仓独立构建。Qatlib 提供通用定义、算法接口与 Zoo 论文。这里保留领域论文的原文主张和证明。跨论文引用可在 Metadata 查询，其他领域仓无需安装。[可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)按需领取。

[版本锁](workflow/baseline.json)固定 Qatlib v2026.12.10 和 Metadata v2026.12.10，数据格式为 v4。

## 实际调用

安装 [elan](https://github.com/leanprover/elan)，在仓库根目录按 [lean-toolchain](lean-toolchain) 和 [Lake 锁文件](lake-manifest.json) 构建指定模块。当前直接依赖只有 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。 本仓使用 [qatlib-env](https://quantum-atlas-ai.github.io/qatlib-tools/) 管理本地 Lean 和 Lake。

```sh
python3 -B scripts/check.py plan --target QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
qatlib-env run --no-prepare -- python3 -B scripts/check.py cache --target QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
qatlib-env run -- lake build +QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
```

```lean
import QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
```

[消费者示例](verification/BrickFrameConsumer.lean) · 对 BrickShad23 中的周期边界模型，验证两量子比特与四量子比特的未归一化迹分别为 60 和 4,752。

## 固定版论文

[原文清单](workflow/batch.json)记录本例所选范围。需要 Python 3.11 以上版本。先从仓库根目录列单，再按相同选择批量下载并核对 SHA-256。

```sh
python3 -m venv ../QatlibClassicalShadows-paper-tools
. ../QatlibClassicalShadows-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibClassicalShadows-papers
```

## 完整验收

首次构建还需准备锁定的上游。以下命令用于整仓验证，完整门禁见 [GitHub Actions](.github/workflows/verify.yml)。

```sh
python3 -B scripts/check.py lint
qatlib-env run --no-prepare -- python3 -B scripts/check.py cache
qatlib-env run -- lake build
qatlib-env run -- python3 -B scripts/check.py audit
qatlib-env run -- lake --no-build lean verification/BrickFrameConsumer.lean
```

[工具与上游版本](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
