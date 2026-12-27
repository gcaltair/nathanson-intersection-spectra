# Nathanson 第 2、6 题与论文 §§1–3 对照

**审读结论**　两题均有双向判据，固定半群 S 和任意预给交集 C 均保留。谱 X 只记录等式成立的正整数阶。一般判据不保证有限步可判定。

## 原题条件

| 原文 | 论文与 Lean 对应 |
|---|---|
| [第三版第 1 页](https://arxiv.org/pdf/2604.04781v3#page=1) 定义乘积及指标族 | 乘积恰含 h 个因子，可重复，保留次序。Q 无限，不同成员无限，允许重复。见 `OriginalFormulation.lean` 的 `Nathanson.as_power`、`infinite_iff`、`range_iff`。 |
| [第 2 页第 2 题](https://arxiv.org/pdf/2604.04781v3#page=2) | `Nathanson.H` 明写值域无限、交集恰等于 C、谱恰等于 X。定理 3.2 对应 `Nathanson.problem_two`，经 `two_iff` 对接。 |
| [第 3 页第 6 题](https://arxiv.org/pdf/2604.04781v3#page=3) | `Nathanson.Chain` 要求相邻包含，变化的下标集合无限，允许相邻相等。从 0 起只是重编号。定理 2.1 对应 `Nathanson.problem_six`，经 `chain_iff`、`six_iff` 对接。 |

正文第 1 节称成员为子集，未要求逐个非空。第 2 题依此允许空成员。若另加非空要求，仅在 C 为空且所有正阶都成功时可能改变答案。此时须且只须 S 无限且每个正阶的映射 x ↦ xʰ 均非常值。第 6 题各项自动非空。见 `CardinalRoom.lean` 中 `Nathanson.CardinalBounds` 下的 `nonempty_iff`、`top_empty_iff`、`chain_has_members`。

## 两个逆向构造

**第 6 题。** 所有阶共用一个无限集合 B ⊆ S ∖ C。每个成功阶 h 的每个外部乘积 x ∉ Cʰ，都只能找到有界多个外部字母互不重叠的表示，上界可依赖 h、x。失败阶各保留一个可反复避开有限删除的乘积。可把 B 缩成可数无限集，任意无重复枚举，每次删一个，得到严格递减的实现。见 `SemigroupSpectra.lean` 中 `ProductIntersections.Pack`、`one_at_a_time`、`erase_all`。

**第 2 题。** 必须有 0 ∉ X、1 ∈ X 且 S ∖ C 无限。所有颜色共用每个失败阶的一个额外乘积。对每个成功阶应排除的乘积指定一种颜色。同色要求须能同时满足，由两条有限字规则生成的阻碍判定。逐色选取失败表示，与 C 合并成成员。第一阶保证交集恰为 C。再添加可数多个互异的 S ∖ {bₙ}，其中 bₙ ∉ C。每个新增集合都包含某个旧成员，故保留所有共同乘积。借助从 Q 到 Q ⊔ ℕ 的满射重编号，保留原指标集。见 `ProductIntersections.General` 下 `FiniteObstructions.lean` 的 `unblocked_iff`、`obstruction_test` 和 `IndexedSpectra.lean` 的 `Realizes.extend`、`split_index`。

## 判据的范围

第 2 题的右端已消去待求集合族。阻碍由运算、C、X 和共同乘积独立定义，仍须寻找共同乘积和着色，推导可有无限多个前提。当 |Q| ≥ max(ℵ₀, |C|) 时只须逐个检查单点阻碍。见 `Nathanson.CardinalBounds.room_iff`、`core_bound` 及 `ProductIntersections.General.countable_test`。可数交集时结论与无限指标的大小无关。

一般情况下，定理 3.3 把仅第三阶失败化为集合覆盖，第 6 题还要求每点从某时起一直被覆盖。两题可有不同答案，且全部有限子集通过仍可能整体受阻。对应 `ProductIntersections.Covers` 下的 `cover_iff`、`eventual_iff`、`separation`、`genuine_infinite_edge`。

§1 的复杂性及截面结论可查 `StandardComplexity.lean` 的 `Nathanson.indexed_analytic`、`chain_analytic`、`integer_complexity`、`integer_even_complete`、`cantorian_sections`，以及 `IntegerEncoding.hereditary_sections`、`universal_sections`。本次核查比较原文、论文证明和 Lean 声明。编译结果以复验日志为准，历史优先权需另行核实。
