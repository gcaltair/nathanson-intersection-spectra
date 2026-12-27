# Nathanson 第 2、6 题　论文、证明与核验记录

2026 年 12 月 27 日定稿。研究稿未经外部同行评审，未对外投稿或发布。

**结论**　按给出完整充要条件来理解“确定所有谱”，两题均有答案。任意给定半群、交集和原文的指标条件均保留。一般答案允许无限集合和无穷分支，不能保证有限步计算。经公开查新，未检出同等一般解答。无法证明绝对首创。

## 阅读顺序

1. [中文结论、判据和原创性](sumsets/nathanson_priority.md)与[独立查新详录](sumsets/independent_nathanson.md)。
2. [主论文 PDF](sumsets/PrescribedIntersections.pdf) 第 3 页定理 2.1 解第 6 题，第 4 页定理 3.2 解第 2 题，第 5 页给出空成员约定和集合覆盖例子。[LaTeX 源稿](sumsets/PrescribedIntersections.tex)。
3. [逐项核查](sumsets/final_correspondence.md)和[形式定义对照表](sumsets/correspondence.md)。[Lean 原题接口](sumsets/OriginalFormulation.lean)第 118–127 行是谱族，第 162、170 行是两个双向定理。第 41 行定义递减和无穷次变化。
4. [复验日志](verification/sumsets.log)第 211–217 行对应两道主定理，文件结尾是全量审计。[额外的文件核验](verification/integrity.log)检查每个模块的哈希与回放记录。

谱指交集的 h 重积恰好等于各成员的 h 重积之交的全部正阶 h。第 2 题通过对要排除的乘积分组来刻画可实现性。第 6 题只需一个共同外部集合，检查同一乘积是否有任意多组彼此不共用外部元素的表示。[原文第三版](https://arxiv.org/pdf/2604.04781v3#page=1)正文第 1 节的一般族允许空成员。若要求逐个非空，另见 [CardinalRoom.lean](sumsets/CardinalRoom.lean) 的 `problem_two_nonempty`。这个歧义不影响第 6 题。

## 配套论文

所有 PDF 都有同名 TeX 源文件，位于 sumsets 目录。表中列出的结果均从同一组问题出发。阅读两道一般判据无须先读这些资料。

| 论文 | 主要内容 | 核查范围 |
|---|---|---|
| [无限交换群的有限交集](sumsets/FiniteCores.pdf) | 非空有限交集的完整有限前缀测试，空交集分类，环境群变化，整数反例 | [有限判据](sumsets/ScalarIntrinsic.lean)、[整表实现](sumsets/ExactRows.lean)、[空交集](sumsets/EmptyIndexed.lean)、[执行算法](sumsets/ScalarDecide.lean) |
| [六点例子](sumsets/SixPoint.pdf) | 同一六点交集在所有相关嵌入中的答案，区分第 2、6 题 | [全部嵌入](sumsets/IndexedGapAmbient.lean) |
| [整数交集](sumsets/IntegerCores.pdf) | 四元素构造、整数区间和一维结构 | [Lean 入口](sumsets/StripInteraction.lean)。引用 Granville–Walker 等成果，正文标出的唯一性推论未单独形式化 |
| [联合分类](sumsets/JointSpectra.pdf) | 当可数半群和交集一起变化，哪些谱族对可以同时出现 | [联合定理](sumsets/JointClassification.lean)、[附加性质](sumsets/JointNil.lean)。适用于变化的半群与交集 |
| [指标大小](sumsets/IndexCardinals.pdf) | 何时需要更多指标，补集基数和可定义性 | [基数判据](sumsets/CardinalRoom.lean)。推论 4.3、第 7.1 节与第 8 节仅为纸笔证明，类别覆盖数的识别引用文献 |
| [非交换群](sumsets/NoncommutingCore.pdf) | 一个固定非交换群及有限交集的全谱例子 | [构造](sumsets/NoncommMain.lean)。有限性经 Lean 证明，90 个元素为手工计数 |

[八点整数族的中文证明](sumsets/Cube.zh.md)和[计算指南](sumsets/Computation.md)提供更多复核材料。其余中文笔记按专题分列，早期笔记有时采用较大的充分检查界。最终定理与核验记录以论文、对应源文件和本次日志为准。

## 从头复验

解压后在本文件所在目录操作。需要 Lean 4.37.1、Lake、Git、Python 3.10 或更高版本。使用项目自带的 lean-toolchain 和 lakefile.toml。Mathlib 固定在 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。压缩包不含第三方库和编译产物。

```sh
python3 verify_log.py
lake update
lake exe cache get $(python3 check.py sumsets --imports)
lake env python3 check.py sumsets --replay
```

如已安装同一版 Lean 且已有编译完成的匹配版本 Mathlib，可直接给出其仓库根目录。本次实测走以下路径。需要将该 Lean 工具链的 bin 目录加入 PATH，使 lean 和 leanchecker-paranoid 都能执行。

```sh
python3 check.py sumsets --mathlib /path/to/mathlib4 --replay
```

若本地只有编译器，去掉 `--replay` 仍可重新编译并核查公理，缺少逐模块回放步骤。压缩包内的完整日志包含回放。Python 复核脚本 `verify_log.py` 只查文件与现有记录的一致性。运行 `check.py` 才会重新证明。根目录的 `SHA256SUMS` 记录除该清单自身外的交付文件哈希，可执行 `shasum -a 256 -c SHA256SUMS`。

### 本次记录

- 2026-12-27 05:41:29 至 05:48:21 UTC。Lean 4.37.1，arm64 macOS。项目内 138 个模块，30,431 行源码，全部从空的临时输出目录按依赖顺序构建。外部依赖采用上述已编译 Mathlib。
- 严格使用 `-j1 -DElab.async=false -DwarningAsError=true`。每个模块立即用 `leanchecker-paranoid -v` 回放。模块清单从 [targets.txt](sumsets/targets.txt) 的 22 个入口递归求得，检查没有遗漏的 .lean 文件。
- 验证器在去除注释后检查证明占位、直接新增公理、原生判定和受限声明。抽取 539 份显式公理报告。另从这次生成的模块读取全部 6,961 个内核声明，用 Lean 的 `collectAxioms` 检查传递依赖。5,172 条定理类型记录包括自动生成的辅助项，不等于独立数学结论的数量。
- 依赖只允许 `propext`、`Classical.choice`、`Quot.sound`。没有 `sorryAx` 或自设公理。演示用途的 `#eval` 不进入证明。数值测试另存于 [calculations.log](verification/calculations.log)，Python 程序没有整体形式化。
- 编译与回放核验的是形式化命题及其推导。原文、论文和 Lean 声明之间的对应另行逐项核对。外部文献、历史优先权及文字版的全部解释不在内核核验范围内。

重编主论文可进入 sumsets 目录，在有 newtx 等所列宏包的 TeX 环境中对 PrescribedIntersections.tex 运行三次 `pdflatex -halt-on-error PrescribedIntersections.tex`。配套论文同理。
