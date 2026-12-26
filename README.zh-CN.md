[English](README.md) · **简体中文**

# SpecCone · Lean 4 证明审计

**Lean 4 显示“不依赖任何公理”。这个不等式到底是谁证的？**

![同一个不等式 n ≤ n + 1 的四个版本。只有第二版为当前的 n 构造了证明。四版都标为 REVIEW。](docs/assets/hero_4way_revision.svg)

```sh
python3 -m speccone demo
snap=speccone/snapshots
python3 -m speccone diff "$snap/v1_smuggled_fail" "$snap/v4_dead_constructor_trap" --json
```

[Lean 4 作者与审稿人](#lean) · [RLVR / AI4Math 工程师](#rlvr) · [Dafny / Verus 与 CI](#ci)

在仓库根目录用 Python 3.10 或更高版本运行以上命令。扫描源码无需安装 Lean、Mathlib 或第三方 Python 包。

在 macOS 或 Linux 上，可以用虚拟环境安装命令行工具。

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
speccone demo
```

运行 `speccone web` 可在本地预览。仓库也提供 [PyPI 项目说明](PYPI.md)和 [Hugging Face Space 部署说明](hf_space/README.md)。服务上线前，请从本地源码运行。

<a id="lean"></a>

## 论文和 Lean 4 代码说的是同一个命题吗？

论文声称，对任意自然数 `n`，都有 `n ≤ n + 1`。看看[第一版证明](speccone/snapshots/v1_smuggled_fail/Main.lean#L3)。

```lean
structure StepBound (n : Nat) where
  upper : n ≤ n + 1

theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.upper
#print axioms nextBound
```

谁提供 `h`？调用者。传入的 `h` 里已经有了 `n ≤ n + 1` 的证明，`nextBound` 只把它取出来。`#print axioms` 不会列出定理参数。

论文没有这个前提，代码却要求调用者提供它。这就是规约漂移。SpecCone 沿着返回的字段追溯证明来源，能看出下面三版各改了什么。

| 改法 | 返回的证明从哪儿来 | `speccone diff` |
| --- | --- | --- |
| [第二版构造 `StepBound n`](speccone/snapshots/v2_repaired_pass/Repair.lean#L3) | 用 `Nat.le_succ n` 填入 `upper` 字段，再取出该字段。 | `constructor_repair` |
| [第三版写明前提](speccone/snapshots/v3_honest_conditional/Claim.md) | 仍返回 `h.upper`，正文明确写出了前提 `h`。 | `disclosure_narrowed` |
| [第四版构造后弃用](speccone/snapshots/v4_dead_constructor_trap/Main.lean#L4) | 构造了 `StepBound 0`，却没有用它。最终返回调用者提供的 `hn`。 | `dead_constructor_unlinked`、`new_input` |

**四版的审计结果都是 `REVIEW`，即需要人工复核。** 四版都能在 Lean 4.36.0 下编译。静态扫描不运行 Lean 内核，也无法认证形式化定理与论文陈述一致。

![终端演示和证明摘要，标出 nextBound 的结论来自哪个输入。](docs/assets/terminal_demo_and_label.svg)

审查自动形式化结果时，先把论文原句和 Lean 定理对上。[映射文件](speccone/snapshots/v1_smuggled_fail/speccone.json)记录原文、对应的声明和声称覆盖的范围。

```sh
p=speccone/snapshots/v1_smuggled_fail
speccone scan "$p" --mapping "$p/speccone.json" --format html > review.html
```

如果前提写成类型类参数 `[inst : Bound n]` 呢？这条[定理](tests/fixtures/typeclasses/clean/Main.lean)返回 `inst.upper`。SpecCone 按导入关系跨文件索引项目内的 `class` 和 `instance`，找到可提供该字段的[候选实例 `boundAt`](tests/fixtures/typeclasses/clean/Proofs.lean)。只改这个实例，定理一字不动，`speccone diff` 也能提示 `instance_changed`。

要查看证明项，可在**可信的 Lake 项目**根目录运行 [`speccone scan . --backend lean --export auto`](docs/README.md#export-a-trusted-lake-project)。Lake 可能执行项目代码。普通扫描只读取源码。

[从导出文件追踪指定定理](docs/README.md#follow-a-named-lean-theorem) · [解读审计提示](docs/rules.md) · [核对证据](docs/evidence.md)

<a id="rlvr"></a>

## RLVR 中，多加一个参数就能拿到奖励吗？

要求模型证明 `theorem t : True`，它交回 `theorem t (h : True) : True := h`。代码能编译，模型却把待证结论加进了前提。只看编译结果，就给了模型奖励投机（reward hacking）的机会。

```sh
speccone rlvr-check --theorem t --signature True --code 'theorem t (h : True) : True := h'
```

固定目标签名后，多出的参数会触发 `R1`。这个例子里，基础奖励从 `1.0` 降到 `0.0`。只要评分完成，命令就以状态码 `0` 退出。要判断样本是否被拒绝，请看 JSON 中的 `hard_reject`。

### TRL GRPO

对签名固定的单个任务，先包装已有的批量验证函数，再把奖励函数传给 `GRPOTrainer`。

```python
from speccone.rlvr_gate import FrozenContract, make_trl_reward_func
reward = make_trl_reward_func(verify_batch, FrozenContract("t", "True"))
trainer = GRPOTrainer(model=model, train_dataset=dataset, reward_funcs=reward)
```

### veRL

在奖励模块中，把包装后的函数命名为 `compute_score`。

```python
from speccone.rlvr_gate import FrozenContract, make_verl_reward_fn
task = FrozenContract("t", "True")
compute_score = make_verl_reward_fn(verify_solution, task)
```

让 SpecCone 和验证器读取同一份 Lean 源码。混合任务按样本选择对应的 `FrozenContract`。可以先用[影子模式](examples/rlvr_shadow.py)观察哪些分数会变，保留原评分。

模型也可能保留定理签名，弱化底层定义。在 [Split C](RLVR_BENCHMARK_REPORT.md) 的 40 个预设偏差样本中，固定签名检查给出提示的有 **24/40**，硬性拒绝的有 **0/40**。加入参考定义比对后，40 个偏差全部触发提示，40 个已如实说明变动的对照样本也全部触发。每对样本的 Lean 源码逐字节相同。[奖励函数接入说明](docs/rlvr.md)

<a id="ci"></a>

## 在 CI 中检查 Dafny 和 Verus 规约

[这个 Dafny 排序方法](tests/fixtures/software_bridge/sorting/drifted/Sort.dfy#L10)只承诺 `ensures Sorted(r)`。它对任何输入都返回 `[]`，照样满足规约。空序列也是有序的。

```sh
speccone scan tests/fixtures/software_bridge --backend auto --format sarif > speccone.sarif
```

在覆盖 Lean 4、Dafny 和 Verus 的 [12 对人工构造样例](SOFTWARE_BRIDGE_BENCHMARK.md)中，12 个改动后的文件各触发一条提示，12 个对照文件均未触发。这里只检查源码，各语言的验证器仍需单独运行。在混合语言项目中，要完整追踪 Lean 证明，请指定 `--backend lean`。[如何选择后端](docs/software-bridge.md)

### 只读 GitHub Actions 工作流

在项目中加入以下工作流，即可在每次拉取请求的运行记录中下载 SARIF 2.1.0 报告。

```yaml
name: SpecCone
"on": [pull_request]
permissions: {contents: read}
jobs:
  audit:
    uses: formalaudit/speccone/.github/workflows/speccone-audit.yml@v1.1.0
```

如需锁定到具体提交，在已审查的 SpecCone 仓库根目录运行 `python3 examples/render_ci.py . "$(git rev-parse HEAD)"`，生成调用方的工作流。[审计工作流](.github/workflows/speccone-audit.yml)只把待审仓库当作数据读取，将报告作为可下载的文件上传。报告默认不含[规则链接](docs/rules.md)。

## 没装 Lean，哪些工具能出报告？

在 macOS arm64 上，SpecCone 从源码首次运行命令行扫描耗时 **0.10 秒**。另一次测试从 `PATH` 中移除了 Lean，再用各工具扫描 10 个包含多个源文件的真实仓库。

| 工具 | 生成报告的仓库数 | 测试方式 |
| --- | ---: | --- |
| SpecCone 0.9.0 | **10/10** | Python 源码扫描 |
| [lean-faith](https://github.com/Inaccessible-Aleph/lean-faith/tree/faf4da52a9763660f6f011e8913878fe2deea925) | 0/10 | 命令行工具。单独运行依赖切片器时，10 个仓库均可解析。 |
| [Lent](https://github.com/TWildberger/lean-spec-audit/tree/61293da88b8db4f49136a470d2fc87fd0bf7c576) | 0/10 | Lean 环境预检 |
| [JunkLinter](https://github.com/junk-values/junk-value-linter/tree/6a05b9cbe364e0655945d293680fcd5cfa044b71) | 0/10 | 批量审计 |
| [SafeVerify](https://github.com/GasStationManager/SafeVerify/tree/b291b588a53999a7e837dda61c7dbfe8c550c814) | 0/10 | 本地适配 Lean 4.36 的版本 |

**10/10 只表示生成了报告。** 在 59 项待核查的证明义务中，有 35 项标为阳性，SpecCone **漏报 11 项**，另误报 2 项。未生成报告的工具不参与准确性评分。冷启动只测了一次，未控制缓存，各工具的安装和下载开销也不同。

![本地工具对照，包括安装耗时、受控回归测试、无 Lean 环境测试和两次证明改动实验。](docs/assets/competitor_head_to_head.svg)

**ADV-1 · 隔了三层调用，证明换了。** 在 `nextBound → outer → relay → leaf` 中，只有 `leaf` 从 `(build n).bound` 改成了 `h.bound`。所测版本的 lean-faith 在比较修订时跳过了全部 5 个声明。SpecCone 发现证明依赖发生变化，在 `leaf` 处提示 `S2`，对这次改动的判定仍为 `UNKNOWN`。原不等式依然成立。

**ADV-4 · 用 `1 + 1 = 2` 反驳 `3 < 5`？** 我们直接调用了 lean-faith 的可选分支 `lift_witness_to_lean_refutation`。目标是反驳 `3 < 5`，传入无关声明 `theorem unrelated : 1 + 1 = 2 := rfl`，该分支返回了 `true`。SpecCone 的检查进程要求传入证明体，收到整条声明后返回 `not_checked`。把目标固定为 `¬ (3 < 5)` 后，Lean 拒绝了 `rfl`。

以上结果仅适用于表中所列版本。SpecCone 在发布前也修复了[六个 P1 缺陷](CHANGELOG.md#six-p1-fixes)。[完整对照](docs/comparisons.md) · [实测记录与提交版本](benchmarks/recorded_comparisons.json)

## 一次扫描要多久？

![分别测量单次模型输出的奖励检查、命令行生成 SARIF 和 C++17 读取 lean4export 的耗时与吞吐量。](docs/assets/architecture_and_latency.svg)

| 测量项目 | 本地结果 |
| --- | --- |
| [RLVR 奖励检查](RLVR_BENCHMARK_REPORT.md) | 对 160 条短样本共调用 4,960 次，进程内平均每次 **0.136 毫秒** |
| [命令行生成 SARIF](HARDENING_V09_BENCHMARK_REPORT.md#cli-latency) | 扫描含 100 条定理的单个文件，每次启动新进程，30 次耗时的第 95 百分位数为 **96.7 毫秒** |
| [C++17 读取器](HARDENING_V09_BENCHMARK_REPORT.md#what-the-native-walker-covers) | 遍历 `lean4export 3.1.0` 导出的表达式，同时用绑定栈追溯变量来源，每秒处理 **259 万条表达式** |

在同一批约 1.163 亿条表达式上，[源码与导出文件的配对分析](HARDENING_V09_BENCHMARK_REPORT.md#paired-export-experiment)耗时从 0.2.0 版（Python）的 373.93 秒降至 0.9.0 版（C++17）的 99.50 秒，提速 **3.76×**。两版的 49 条数据流追踪结果均为未知。即使定位到变量的绑定位置，仍可能无法确定导入的函数返回了什么。

## 审稿时，单看定理会漏掉多少证据？

Split A 留出了 128 项 P0 证明义务。单看定理本身，仅 1 项保留了审查时引用的全部 Lean 代码行。加上精简的依赖锥（定理直接或间接依赖的声明），这一数字升至 89 项，完整保留率从 **0.8% 升到 69.5%**。另按 191 个留出的根声明统计，源码字节数与精简 JSON 字节数之比的中位数为 **14.05×**。

![Split A 留出样本中每项证明义务的证据保留率，以及按根声明统计的压缩比。](docs/assets/cone_retention_and_compression.svg)

[PaperSpecDrift-Bench](https://github.com/formalaudit/paperspecdrift-bench) 的 Split C 包含 160 个合成 Lean 项目。其中有 40 对样本，每对的 Lean 代码完全相同，区别在于文档有没有写明结论的适用范围已变。给出论文陈述和形式化覆盖范围说明时，`scope` 能区分 **40/40 对**。只给 Lean 源码时，能区分 **0/40 对**。这些样例也用于开发检查规则，因此结果只反映**受控回归测试**的表现，不能用来估计新项目上的准确率。[测试方法与局限](docs/dataset.md)

## 论文

Qian Peng, Peiwei Wu (2026). *Proof Repair or a Narrower Claim? Auditing Lean 4 Revisions*. Zenodo preprint, [doi:10.5281/zenodo.25654682](https://doi.org/10.5281/zenodo.25654682)（[PDF 与可复现源码](https://zenodo.org/records/25654682)）。

[文档](docs/README.md) · [信任边界](docs/threat-model.md) · [参与贡献](CONTRIBUTING.md) · [引用 SpecCone](CITATION.cff) · [MIT 许可证](LICENSE)
