# 两个谱族能否同时指定

核查时间为 2026 年 12 月 27 日，按 UTC。**在下列公开资料中，未找到与整对谱族分类等价的定理。** 这项判断有检索范围限制，无法排除遗漏或未公开的先行工作。

## 量词与原题

谱记录等式成立的全部正整数阶。对同一可数半群与同一交集，记不最终恒定的递减序列的全部谱为 \(P\)，有无限多个不同成员的一般族的全部谱为 \(T\)。[原文第 1–3 页](https://arxiv.org/pdf/2604.04781v3#page=1)的第 2、6 题要求给定半群与交集，求出对应的谱族。[第一版](https://arxiv.org/pdf/2604.04781v1#page=2)和[第二版](https://arxiv.org/pdf/2604.04781v2#page=2)对应第 2、5 题。

[联合定理](JointClassification.lean)额外回答一个反向问题。哪些 \(P,T\) 可以恰好同时出现？除同时为空外，二者都应是由含 1 的正整数集组成的解析族，都有按包含关系的最小成员，且 \(P\subseteq T\)。\(T\) 还须含全体正整数，并有一份可数的族内清单，每个成员都可由清单中的递减序列取交得到。解析指可写成一个闭集的投影。[精确定义](Profiles.lean)要求第 \(n\) 步与目标在小于 \(n\) 的全部阶上一致。对递减取交序列，选取子序列即可满足这一要求。

反向构造可随**整对**目标变化。选定后须对所有单谱共用同一半群与交集，并排除任何额外的谱。它没有要求交换性。同一构造可适用每个无限指标集。非空时，每个递减谱可用逐步删去一个元素的序列实现，每个一般谱可先用两个集合确定，再扩成满足原题条件的无限族。原题中逐个指定半群、交集的判据须另行证明。

## 最接近的工作

| 已核对的来源 | 已知结果及范围 |
|---|---|
| [van Doorn、Monticone、Tang 定理 1.1、1.2 及第 3 节](https://arxiv.org/pdf/2604.18869v2#page=2)，[附录链接的 Lean 源码](https://gist.githubusercontent.com/pitmonticone/a55e4bcf3f036e302725bf5f1616c135/raw/d3171921134d1a1def48f322fb00034e40074274/Nathanson_IPSSS_P10_P11.lean) | 给定单谱后选半群。源码 `asdglobalH`、`RealizableHQ_Semi` 都在单谱内部量化半群。`pairGoodSet_surjective` 已给出交换幺半群中的两集合实现。第 3 节已用截断词拼接，在单个失败阶的构造中每步删除一个字母。其附录所说的合并两种分类，对应旧版的全局问题。 |
| [Badalov 定理 1 及文末](https://doi.org/10.6084/m9.figshare.35188537.v1)，[作者说明](https://eliasbadalov.github.io/fixed-group-sumset-intersection-spectra.html) | 每个无限交换群中可先选一个交集，令所有含 1 的谱都出现。由此已有 \(P=T\) 且二者均含全部合法谱的重要特例。[Wave 55.6](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/90fc73b245b69b2faff08456727df63197d698ae/results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md)在整数群中按单谱选交集。 |
| [SCOPE-Science](https://github.com/SCOPE-Science/SCOPE2026/blob/a7a700d7bf71981f88e4fbcd8d485a72188b75a7/2026/11/08/classification-of-empty-core-integer-sumset-intersection-spectra--0fc09945c29e/RESULT.md)、[TrureTuring #44736](https://github.com/the-omega-institute/trureturing/issues/44736)、[JuryBu 第 292 项](https://github.com/JuryBu/swarm_math/blob/c3f31d24669ed3f1ace28b0e2517220be5019e7f/results/292_nathanson_sumset_intersection_empty_and_singleton_spectra/README.md) | 空交集或单点交集已有明确的整数谱族描述。#44736 是问题登记及证明思路。 |
| [TrureTuring 第 10 题](https://github.com/the-omega-institute/trureturing/pull/46403)和[第 14 题](https://github.com/the-omega-institute/trureturing/blob/c8c45c1b77e2a3d0e54cdeaaefb47a6ef32bd165/Problems/nathanson-2026-problem14-infinite-spectrum.md) | 第 10 题处理跨全部交集的全阶成功性质。第 14 题在非负整数上实现每个目标谱，已用两个集合再扩成无穷多个不同成员的办法。 |
| [Filipów、Kwela、Leonetti 定理 4.2、4.3](https://arxiv.org/pdf/2601.12187#page=10)，[Balcerzak、Leonetti 定理 3.4](https://arxiv.org/pdf/1709.01680#page=11) | 前者用树和相容前缀将任意非空解析集同时实现为两种极限点集，后者有同时指定嵌套闭集的结果。它们提供可比较的方法先例。研究对象是子序列的极限点，未给出乘积等式阶数的联合分类。 |

**一个能直接看出区别的推论。** 取 \(P=T=\{\{1\},\{1,2,3\},\{1,2,4\},\mathbb N_{>0}\}\)。有限族自动解析，各成员用常值序列逼近。由联合定理，固定半群和交集后，两个谱族可以相同，且既不对并封闭，也不对交封闭。中间两个成员的交为 \(\{1,2\}\)，并为 \(\{1,2,3,4\}\)，均不在族中。[旧版第 10 题](https://arxiv.org/pdf/2604.04781v2#page=20)讨论跨半群的全局并封闭性。这里的有限例子是本次从联合定理作出的推论。

## 检索范围

复查 arXiv 全文与版本、OpenAlex 引文、DataCite、Figshare、GitHub 代码与提交、议题和拉取请求，并追溯公开自动解题条目所引的原稿。使用 2604.04781、2604.18869、新旧题号及 product intersection sets、sumset intersection spectra、common core、countable semigroup、analytic family、joint、limit points 等组合词。Semantic Scholar 及 GitHub 部分接口限流，原稿附录的代码直接读取指定版本。外部 Lean 代码仅核对命题和量词，未在此重编。公开索引可能漏收，日期与自动解题站的完成标签均不足以认定首创。
