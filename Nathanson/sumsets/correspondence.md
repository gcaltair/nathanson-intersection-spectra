# 原题核对与结论边界

以 [Nathanson 第三版](https://arxiv.org/abs/2604.04781v3) 为准。旧版第 2、5 题分别对应第三版第 2、6 题。以下记指定交集为 C，目标谱为 X。谱指等式成立的全部正整数阶数。

## 原题条件逐项核对

| 原文 | 交付代码中的独立写法 | 与主体证明的联系 |
|---|---|---|
| 半群 S 固定，C 为 S 的任意给定子集 | [OriginalFormulation.lean](OriginalFormulation.lean) 中的 `[Semigroup S]`、`C : Set S` | `Nathanson.law` 直接采用原运算及结合律，允许空核心 |
| 恰 h 个因子，允许重复，非交换时保持顺序 | `power C 1 = C`，之后每次右乘 C | `as_power` 证明与 `Word` 的有限列表左结合乘积等价 |
| [第 1 节](https://arxiv.org/pdf/2604.04781v3#page=1) 要求 Q 无限且族的不同成员有无穷多个 | `[Infinite Q]` 和 `(Set.range A).Infinite` 分列 | `infinite_iff`、`range_iff`。下标可以重复，未擅加单射条件。一般族允许空成员 |
| 交集恰等于 C | `(⋂ q, A q)=C` | `data_iff`，双向蕴含 |
| [第 2 题](https://arxiv.org/pdf/2604.04781v3#page=2) 取所有这些集合族的谱 | `X ∈ Nathanson.H Q C` | `two_iff`，主结论 `Nathanson.problem_two` |
| [第 2 节](https://arxiv.org/pdf/2604.04781v3#page=3) 逐项递减，无穷多次变化 | `Chain` 使用相邻包含及发生变化的自然数集合无限 | `chain_iff`，自动每项非空且不同成员无限。下标从零起，只差重编号 |
| [第 6 题](https://arxiv.org/pdf/2604.04781v3#page=3) 取所有这些序列的谱 | `X ∈ Nathanson.Hstar C` | `six_iff`，主结论 `Nathanson.problem_six` |
| 谱只记录正阶 | `Spectrum` 明写 `0<h` | 0 在谱中一律排除。加法辅助表取零行 {0}，无单位元的半群不使用空乘积 |
| 加法和集 | [AdditiveOriginal.lean](AdditiveOriginal.lean) 中 Mathlib 的逐点集合加法，`h • C` 表示集合相加 h 次 | `as_sumset`、`sums_two`、`sums_six`。这里与把每个字母单独乘 h 的像集有区别 |
| 可数半群上界与固定整数交集下界 | [StandardComplexity.lean](StandardComplexity.lean) 使用 Mathlib 的 `AnalyticSet`、`Continuous`、`MeasurableSet` | [PolishBridge.lean](PolishBridge.lean) 比较有限前缀和标准乘积拓扑。`integer_complexity` 含两族相等、上界达到、补集非解析、非 Borel 和全偶数阶成功时仍非 Borel |

第 1 节的通用约定与 [后文列举特殊族的文字](https://arxiv.org/pdf/2604.04781v3#page=13) 请按各自语境区分。我们从第 1 页上定义的一般族出发。空交集且要求所有阶成功时，第 2 题可以含一个空成员。若另行禁止空成员，本分支可行当且仅当 S 无限，且每个正整数 h 对应的映射 x ↦ xʰ 都非常值。见 [CardinalRoom.lean](CardinalRoom.lean) 的 `problem_two_nonempty`。第 6 题无需另加条件。

## 判断是否回答了“确定所有谱”

* 任意半群的两个判据是集合论上的充要条件，右边消除了待求的原集合族。第 2 题的阻碍由两条作用于有限字串的规则生成，可以含无穷分支。若指标足够多，尤其给定交集至多可数，只需排查单个禁项的阻碍。第 6 题只需一个公共外部集合和各乘积表示之间的相交关系。
* 判据没有给任意输入提供有限步骤的算法。整数上存在一个固定的 C，任何只用阶数取值、补集和可数并交的构造都不足以刻画可实现性。这个限制即使允许任意固定的数值参数也成立。该结论没有否认某些子类有有限判据。
* 无限交换群的有限非空交集有更具体的前缀与尾部分类。有限检查需要知道有限倍数像和恢复界。对任意给定的无限 X，尾部条件仍要作为数学条件验证。
* 一条具体的证明能验证一个命题。形式验证不判定历史优先权，也不代替第三方对论文的评审。外部先例和查重范围见[文献核查](nathanson_priority.md)。

## 反例和边界

1. 交集外元素只有有限个时，两题均没有可用的族。
2. [CoverEdges.lean](CoverEdges.lean) 给出第 2 题可行而第 6 题不可行的同一固定半群、交集、目标谱，且该半群交换，所有四项积为零。
3. [FinitePrefixes.lean](FinitePrefixes.lean) 的同一个整数交集上，有一个目标谱整体不可实现，但它在每个有限区间上都与某个真正可实现的谱一致。故不能把对每个有限区间分别找到例子的结论当作全局存在性。
4. [AmbientExample.lean](AmbientExample.lean) 与 [AmbientProof.zh.md](AmbientProof.zh.md) 说明给定有限交集时，环境群的倍数像有时会影响结论。
