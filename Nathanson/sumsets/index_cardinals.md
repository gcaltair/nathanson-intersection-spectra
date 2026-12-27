# 实现一个谱需要多少个集合

2026 年 12 月 27 日核查。在下列公开材料中，未找到与两类基数计算、同一连续映射下的成对实现或波兰半群复杂度界相同的在先结果。检索可能漏收，无法据此认定首创。

## 原题范围

[第三版第 1–3 页](https://arxiv.org/pdf/2604.04781v3#page=1)的第 2、6 题给定半群 \(S\) 与交集 \(C\)。谱由所有满足 \(C^h=\bigcap_q A_q^h\) 的正整数 \(h\) 组成。第 2 题要求指标集 \(Q\) 无限，且有无限多个不同的集合。第 6 题要求序列递减且有无限多次严格变化。[第一版](https://arxiv.org/pdf/2604.04781v1#page=3)和[第二版](https://arxiv.org/pdf/2604.04781v2#page=3)中递减问题是第 5 题。原文摘要提到非空子集，正文第 1 节按子集定义。论文命题 2.3 单独解决要求每个成员非空的版本。

这里研究同一 \(S,C\) 随 \(|Q|\) 变化的答案。给定半群可数时，改用更大的无限指标集没有影响。即使只知道 \(C\) 可数，结论仍成立。若仅知道 \(S\setminus C\) 可数，某些谱可能需要与实数集一样多的集合。这个现象要求排除较小族的所有实现。

## 比对结果

| 公开来源 | 已有结论与本文的关系 |
|---|---|
| [van Doorn、Monticone、Tang，定理 1.1、1.2](https://arxiv.org/pdf/2604.18869v2#page=2) | 允许随目标选择半群，给出全局分类。第 3 节已有截断词构造。允许两个成员的一般族足以实现任意单谱，与固定半群和交集后最少需要多少成员是不同的量词。 |
| [Badalov 原稿](https://doi.org/10.6084/m9.figshare.35188537.v1)及[作者说明](https://eliasbadalov.github.io/fixed-group-sumset-intersection-spectra.html) | 每个无限交换群中能选择同一交集，使每个含 1 的正整数集都由递减序列实现。由此一般族也可实现全部合法谱。 |
| [SCOPE-Science](https://github.com/SCOPE-Science/SCOPE2026/blob/a7a700d7bf71981f88e4fbcd8d485a72188b75a7/2026/11/08/classification-of-empty-core-integer-sumset-intersection-spectra--0fc09945c29e/RESULT.md)、[JuryBu 结果 292](https://github.com/JuryBu/swarm_math/blob/c3f31d24669ed3f1ace28b0e2517220be5019e7f/results/292_nathanson_sumset_intersection_empty_and_singleton_spectra/README.md)、[TrureTuring 单点交集提纲](https://github.com/the-omega-institute/trureturing/issues/44736) | 整数群中空交集或单点交集的递减谱已有分类或相关证明。 |
| [TrureTuring 第 10 题](https://github.com/the-omega-institute/trureturing/pull/46403)及[第 14 题](https://github.com/the-omega-institute/trureturing/blob/d754405f9f4d650084a326f15f01ac50ee195a74/Problems/nathanson-2026-problem14-infinite-spectrum.md) | 第 10 题研究对所有交集均全阶成功的半群。第 14 题研究非负整数加法，在构造中已有扩充两集合族的办法。 |
| [Cardona、Mejía 定义 3.6](https://arxiv.org/pdf/2305.03248#page=7)及[定理 5.1、5.3](https://arxiv.org/pdf/2305.03248#page=15) | 最终处处取不同值的函数族所需的最小基数等于 \(\operatorname{cov}(\mathcal M)\)，这是 Miller 和 Bartoszyński 的经典结果。论文用它识别同一半群的谱族恰在何处发生变化。 |
| [Dodos、Kanellopoulos 例 1](https://arxiv.org/pdf/0805.2033#page=7) | 有限串的无限子集不含无限前缀链这一条件是完全余解析的，已有明确记录。文中证明该条件恰好对应所构造半群的一类谱。 |
| [Bienvenu、Leonetti](https://arxiv.org/abs/2611.21418) | 研究在理想允许的误差下集合是否能写成两个非平凡集合之和。虽同用描述集合论，研究对象与交集谱不同。 |

## 可核对的具体内容

- 论文定理 2.2 给出一般上界。定理 4.1 的例子精确计算限制函数的个数，推论 4.2 说明单独通过每个检验仍可能无法用可数族实现。对应 `CardinalRoom.lean` 的 `singleton_criterion` 和 `Sharp.index_profile`。
- 推论 4.3 在纸上补足极值。固定无限基数 \(\gamma=|C|,\delta=|S\setminus C|\) 和含 1 的谱 \(X\)，在所有能实现该谱且这两个基数符合指定值的半群中，所需最小无限指标基数的最大值为 \(\min(\gamma,\delta^{|\mathbb N_{>0}\setminus X|})\)。边界情形 \(X=\{1\}\) 或全体正整数的最大值均为可数。交换半群也能达到。
- 定理 6.1 计算第二类半群的两个完整谱族。定理 1.1 给出不依赖可变参数的例子。定理 1.2 与 1.3 在固定映射的像上指定答案，半群可随整对目标或整套基数要求改变。对应 `Joint`、`Paths`、`Category` 三个命名空间。Lean 使用函数最终取不同值的表述，与覆盖数的等同引用上表文献。
- 第 7.1 节的半群拓扑和第 8 节的交换律版本、锐利的射影层级界是额外的纸笔证明，未纳入 Lean。射影层级按判定集合成员需要交替几次“存在一条序列”和“对任意一条序列”来区分复杂程度。第 8 节只对给定连续映射的像规定两个目标，未声称分类所有不可数半群的整个谱族。
- 使用 arXiv 标题、摘要和全文检索与公开代码库的指定版本。检索组合包括 2604.04781、2604.18869、product intersection sets、sumset intersection spectra、cardinality、Polish semigroup、coanalytic、projective complexity、common core。相关工作按公开原稿或代码库内容说明，未在这里重编外部代码。
