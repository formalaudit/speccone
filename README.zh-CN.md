# SpecCone · Lean 4 证明审计

[![CI](https://github.com/formalaudit/speccone/actions/workflows/ci.yml/badge.svg)](https://github.com/formalaudit/speccone/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/speccone.svg)](https://pypi.org/project/speccone/)
[![DOI](https://img.shields.io/badge/Paper-10.5281%2Fzenodo.25654681-006C70.svg)](https://doi.org/10.5281/zenodo.25654681)
[![HF Space](https://img.shields.io/badge/Demo-Hugging%20Face%20Space-FFD21E.svg)](https://huggingface.co/spaces/QianPeng01/speccone-lean4-proof-audit)
[English](README.md)

**Lean 显示“不依赖任何公理”。证明会不会是调用者传进来的？** SpecCone 追溯定理用到的前提，帮你看清两版证明之间的差别。

```sh
pip install speccone && speccone demo
```

[**在线试用**](https://huggingface.co/spaces/QianPeng01/speccone-lean4-proof-audit) · 也可以用 `uvx speccone demo` 直接运行 · Python 3.10+

![同一个不等式 n ≤ n + 1 的四版证明。只有第二版为当前的 n 构造了证明。](docs/assets/hero_4way_revision.svg)

[Lean 作者与审稿人](#lean) · [RLVR 工程师](#rlvr) · [Dafny 与 Verus 项目维护者](#ci)

## 用 v1.2.0 看这次提交改了什么

```sh
speccone pr-diff base/ head/ --targets Project.result
speccone prompt-pack head/ --root Project.result --format md
speccone mcp --workspace-root "$PWD"
```

[PR 差分](docs/pr-diff.md)默认只列三条新增风险，每条都能跳到源码。加上 `--fail-on-new-p0`，才会因新增 P0 信号拦截。需要细查时，可[导出单个定理的审阅材料，或使用五个本地 MCP 工具](docs/mcp.md)。读内核导出时，[返回值的来源](docs/export-flow.md)和求值过程中用过的参数分开显示。

在[固定版本的 10 个 Mathlib 项目](docs/mathlib.md)中，S0 错误检查和无契约门控对 1,010 个库文件均为 **0 误报**。检查完整源码树时，两项都检出了全部 10 个直接使用 `sorry` 的文件。

<a name="lean"></a>

## 这个不等式是谁证的？

论文写的是 `∀ n : Nat, n ≤ n + 1`。[第一版定理](speccone/snapshots/v1_smuggled_fail/Main.lean#L3)却多了一个参数 `h`。

```lean
structure StepBound (n : Nat) where
  upper : n ≤ n + 1

theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.upper
#print axioms nextBound
```

调用者传进来的 `h` 已经包含了不等式的证明。`nextBound` 只把它取出来。`#print axioms` 不会列出定理参数。

安装包里自带四版源码。先比较第一版和第四版。

```sh
snap=$(python -c 'from importlib.resources import files; print(files("speccone") / "snapshots")')
speccone diff "$snap/v1_smuggled_fail" "$snap/v4_dead_constructor_trap" --json
```

| 相对第一版的改动 | 最终返回的证明 | `speccone diff` |
| --- | --- | --- |
| [第二版构造记录](speccone/snapshots/v2_repaired_pass/Repair.lean#L3) | `(stepBound n).upper`，由 `Nat.le_succ n` 给出 | `constructor_repair` |
| [第三版写明前提](speccone/snapshots/v3_honest_conditional/Claim.md) | 仍是 `h.upper`，论文补上了这个前提 | `disclosure_narrowed` |
| [第四版在零处构造记录](speccone/snapshots/v4_dead_constructor_trap/Main.lean#L4) | 返回调用者传入的 `hn`，构造的 `stepBound 0` 没有用上 | `dead_constructor_unlinked`、`new_input` |

沿用上面的 `$snap`，用[映射文件](speccone/snapshots/v1_smuggled_fail/speccone.json)把论文原句和 Lean 声明对应起来，再生成 HTML 报告。

```sh
p="$snap/v1_smuggled_fail"
speccone scan "$p" --mapping "$p/speccone.json" --format html > review.html
```

### 跨文件追踪类型类实例

[Main.lean](tests/fixtures/typeclasses/clean/Main.lean#L3) 接收 `[inst : Bound n]`，返回 `inst.upper`。SpecCone 沿着导入关系找到 [`class Bound`](tests/fixtures/typeclasses/clean/Defs.lean#L2) 和候选实例 [`instance boundAt`](tests/fixtures/typeclasses/clean/Proofs.lean#L3)。在 SpecCone 仓库根目录运行下面几行，只替换临时副本里的实例。

```sh
src=tests/fixtures/typeclasses
rev=$(mktemp -d)
cp "$src"/clean/*.lean "$rev/"
cp "$src/variants/Axiom.lean" "$rev/Proofs.lean"
speccone diff "$src/clean" "$rev"
```

定理一字没改，`boundAt` 却改用了公理。`diff` 会报出 `instance_changed`。查看 [`local_instances`](docs/evidence.md#local-typeclasses) 可以知道有哪些候选实例。

要查看证明项，在使用 Lean 4.36.0 的**可信 Lake 项目**根目录运行[自动导出](docs/README.md#export-a-trusted-lake-project)。

```sh
speccone scan . --backend lean --export auto --strict-export \
  --lean4export-bin "$(lean --print-prefix)/bin/leanexport"
```

<a name="rlvr"></a>

## 给模型打分前，先看它有没有改题

要求模型证明 `theorem t : True`。下面的回答能编译，因为它把待证结论加进了前提。

```sh
speccone rlvr-check --theorem t --signature True --code 'theorem t (h : True) : True := h'
```

多出的参数触发 `R1`，JSON 中会显示 `"hard_reject": true` 和 `"reward": 0.0`。退出码 0 表示评分完成。

### TRL GRPO

对单个任务，先包装已有的批量验证函数，再把奖励函数传给 `GRPOTrainer`。

```python
from speccone.rlvr_gate import FrozenContract, make_trl_reward_func
reward = make_trl_reward_func(verify_batch, FrozenContract("t", "True"))
trainer = GRPOTrainer(model=model, train_dataset=dataset, reward_funcs=reward)
```

### veRL

在奖励模块里，把包装后的验证函数命名为 `compute_score`。

```python
from speccone.rlvr_gate import FrozenContract, make_verl_reward_fn
task = FrozenContract("t", "True")
compute_score = make_verl_reward_fn(verify_solution, task)
```

让 SpecCone 和验证器读取同一份 Lean 源码。混合任务可以[按样本选择目标签名](docs/rlvr.md)。用[影子模式](examples/rlvr_shadow.py)可以先看看哪些分数会变。

<a name="ci"></a>

## 在 CI 中检查 Dafny 和 Verus 规约

[这个 Dafny 排序方法](tests/fixtures/software_bridge/sorting/drifted/Sort.dfy#L10)对任何输入都返回 `[]`，照样满足 `ensures Sorted(r)`。空序列也是有序的，规约里没要求保留输入中的元素。

```sh
speccone scan . --backend auto --format sarif > speccone.sarif
```

把下面的工作流保存为 `.github/workflows/speccone.yml`，每次拉取请求运行后都能下载 SARIF 2.1.0 报告。

```yaml
name: SpecCone
"on": [pull_request]
permissions: {contents: read}
jobs:
  audit:
    uses: formalaudit/speccone/.github/workflows/speccone-audit.yml@v1.2.0
```

[工作流](.github/workflows/speccone-audit.yml)会把报告上传为 `speccone-audit-sarif`。在混合语言项目中追踪 Lean 证明时，[指定 `--backend lean`](docs/software-bridge.md)。

## 基准结果

[PaperSpecDrift-Bench](https://github.com/formalaudit/paperspecdrift-bench) 的 Split C 有 40 对样本，每对的 Lean 源码完全相同。一份文档漏写了限制条件，另一份把它写清楚了。

| [Split C 检查方式](docs/dataset.md#revision-pairs-and-split-c) | 未披露限制时触发提示 | 已披露限制时触发提示 | 成功区分的样本对 |
| --- | ---: | ---: | ---: |
| [RLVR，固定签名](RLVR_BENCHMARK_REPORT.md#split-c-decisions) | 24/40 | 24/40 | 0/40 |
| RLVR，加入参考定义 | 40/40 | 40/40 | 0/40 |
| `scope`，只读 Lean 源码 | 39/40 | 39/40 | 0/40 |
| `scope`，加入论文陈述和覆盖范围说明 | 40/40 | 0/40 | **40/40** |

前两列统计触发提示的样本数。两种 RLVR 设置下，未披露限制的样本被拒绝的比例均为 **0/40**。

| 审查任务 | 实测结果 |
| --- | --- |
| 在 Split A 留出集上[保留全部引用的 Lean 代码行](docs/assets/cone_retention_and_compression.svg) | 只看定理时，完整保留引用行的证明义务占 **1/128**，加上依赖后升至 **89/128**。191 个根声明的压缩比中位数为 **14.05 倍**。 |
| 在 Lean、Dafny 和 Verus 中[查找规约改动](SOFTWARE_BRIDGE_BENCHMARK.md) | 12 个改动文件各触发一条提示，12 个对照文件均未触发。 |

### 本地耗时

| 测量项目 | 结果 |
| --- | --- |
| [RLVR 评分](RLVR_BENCHMARK_REPORT.md#single-worker-latency)，对 160 条短样本调用 4,960 次 | 平均每次 **0.136 毫秒** |
| [命令行生成 SARIF](HARDENING_V09_BENCHMARK_REPORT.md#cli-latency)，启动 30 次新进程，每次扫描 100 条定理 | 第 95 百分位为 **96.7 毫秒** |
| [C++17 读取器](HARDENING_V09_BENCHMARK_REPORT.md#what-the-native-walker-covers)，读取 `lean4export 3.1.0` | 每秒 **259 万条**表达式 |
| [配对分析](HARDENING_V09_BENCHMARK_REPORT.md#paired-export-experiment)，约 1.163 亿条表达式 | 从 0.2.0 版（Python）的 373.93 秒降至 0.9.0 版（原生实现）的 99.50 秒。两版都未能完整追踪这 49 条数据流。 |

## 论文

Qian Peng and Peiwei Wu (2026). [*Proof Repair or a Narrower Claim? Auditing Lean 4 Revisions*](https://doi.org/10.5281/zenodo.25654681). [PDF 与源码（v2.0.0）](https://zenodo.org/records/25659416)

## 适用边界与局限

- 源码扫描标出值得复核的位置。Lean 内核重放和各语言的验证器需要单独运行。定理是否符合论文原意，仍需人工判断。
- `--export auto` 会运行 `lake`，可能执行项目代码。只在可信项目中启用。
- Split C 是开发规则时用过的受控回归测试集。结果反映已知样例上的表现，不能据此估计新项目上的准确率。
- ADV-7 从 `PATH` 移除 Lean 后，SpecCone 0.9.0 在 **10/10** 个仓库生成了报告。在 59 项证明义务中，召回率为 **24/35**，另有 **2 项误报**。
- [对照实验](docs/comparisons.md)列出了完整提交哈希和测量方法。[威胁模型](docs/threat-model.md)说明了各项检查的信任前提。

[使用指南](docs/README.md) · [检查规则](docs/rules.md) · [参与贡献](CONTRIBUTING.md) · [引用 SpecCone](CITATION.cff) · [MIT 许可证](LICENSE)
