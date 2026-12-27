# Nathanson 第 2、6 题独立文献核查

检索日为 2026-12-27，日期按 UTC。下文将等式成立的正整数阶数组成的集合称为谱。固定半群 \(S\) 和交集 \(C\) 后，所有可实现的谱组成谱族。检索比较的是定理范围，没有独立重跑外部证明仓库。

## 结论

| 研究结果 | 本轮核查 |
|---|---|
| 指定任意半群、任意交集的两种判据 | 未检出同范围定理。第 2 题最值得突出的是用有限词生成阻碍、指标数足够时只查单点，以及任意覆盖问题都可以在只缺第 3 阶时出现。第 6 题应强调对每个可实现谱，所有阶共用一个可数无限外部集合，按任意顺序每步删一个元素都能实现原谱。两者是充要条件，未给一般的有限算法。 |
| 任意无限交换群中逐个指定有限交集 | 未检出等价的有限表分类、有限条递减序列替代一般族的结果，或给定有限倍数像时空交集的双重分类。整数空集、单点和若干交集可选的结论已有先例。整数情形的恢复上界还有一个经典代数来源，见下文。 |
| 一个固定的整数交集产生解析完备的谱族及通用截面 | 未检出同题结果。最能说明区别的是同时给出两个谱族相等、限制所有正偶数阶成功仍非 Borel，以及用同一个交集实现所有解析族的截面。解析完备指每个解析集合的成员问题都能通过连续变换归到这里。截面指固定部分阶数的状态，只让其余指定阶数变化。 |

**可支持的表述是“在列明的公开来源中未找到同等结论”。** 不能据此认定全球首创，也不能从已有个别特例推出第 2、6 题已经整体解决。

## 逐题复核直接竞争结果

2026-12-27 05:42 UTC 再查。采用同一标准比对。先指定 \(S,C\)，第 2 题还先指定无限指标集 \(Q\)。对任意候选 \(X\)，前人成果若给出全部可实现谱，或给出可直接判明同一存在命题的等价条件，都计为完整先例。不要求前人采用同一术语、证明路线或 Lean。只给出某些可行谱、仅判断一个阶数、允许另选交集的结果分别记录。

### 第 2 题，一般族

**未查到保留全部条件的完整解答或等价命题。** [v3 第 2 页](https://arxiv.org/pdf/2604.04781v3#page=2) 的第 2 题先给交集，并专门举了空交集的情形。紧邻的第 3 题才对交集取并。三版题号相同，但[第一版第 1 页](https://arxiv.org/pdf/2604.04781v1#page=1) 未要求指标集与不同成员数都无限，[第二版第 1 页](https://arxiv.org/pdf/2604.04781v2#page=1) 和[第三版第 1 页](https://arxiv.org/pdf/2604.04781v3#page=1) 已明确这两项。旧版题号相同不能作为条件完全相同的证据。

- **最易误判为全解的结果。** [van Doorn–Monticone–Tang 的正式命题与定义](https://arxiv.org/pdf/2604.18869v2#page=1) 和[配套 Lean 源码](https://gist.githubusercontent.com/pitmonticone/a55e4bcf3f036e302725bf5f1616c135/raw/d3171921134d1a1def48f322fb00034e40074274/Nathanson_IPSSS_P10_P11.lean) 一致。源码第 1204–1205 行的 `RealizableHQ_Semi` 在目标谱给定后才选择半群，第 986 行的两集合定理也可另选交换幺半群。第 2 题不能更换原半群、原交集，且仅有两个不同成员不合 v3 定义。
- **最接近的固定环境结果。** [TrureTuring 第 14 题源码第 733–737 行](https://github.com/the-omega-institute/trureturing/blob/5c046d2dd54967c70947e69795ed4f26663df650/D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.lean#L733-L737) 保留任意无限 \(Q\) 与无限像。目标 \(X\) 先给定，随后构造两个集合及扩充族。[第 681–682 行](https://github.com/the-omega-institute/trureturing/blob/5c046d2dd54967c70947e69795ed4f26663df650/D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.lean#L681-L682) 明写扩充后的交集由这两个集合确定。[第 13 题源码第 654–657 行](https://github.com/the-omega-institute/trureturing/blob/5c046d2dd54967c70947e69795ed4f26663df650/D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.lean#L654-L657) 更明确给出有限集合对，适用于有限目标。扩充已有集合对的方法已有先例。
- **交集先于目标选定的结果。** Badalov 定理 1 对每个无限交换群给出一个通用交集，文末把严格递减的序列转成一般族。它完全决定了这些特制交集的两种谱族。任意外部指定的 \(C\) 仍未涵盖。[原稿和源码下载页](https://doi.org/10.6084/m9.figshare.35188537.v1)

在以上结果中未查到固定 \(S,C,Q\) 后用同一批失败见证同时排除各成功阶的额外乘积、并处理所需指标数的充要判据。单独引入颜色或选择见证不宜作为首创性依据。

### 第 6 题，递减序列

**未查到保留全部条件的完整解答或等价命题。** [v3 第 3 页](https://arxiv.org/pdf/2604.04781v3#page=3) 的第 6 题指定交集，第 7 题才允许交集变化。逐步严格递减的先例同样纳入比较，因为可从递减且无穷多次变化的序列中选出严格递减的共尾子列，所有交集不变。

- **与一般判据最接近的先例是 TrureTuring 的中间定理。** [第 10 题源码第 307–309 行](https://github.com/the-omega-institute/trureturing/blob/5c046d2dd54967c70947e69795ed4f26663df650/D5/S3/Combinatorics/GroupWords/NathansonProblem10.lean#L307-L309) 已逐个给定正阶 \(h=n+1\) 和目标乘积 \(x\)，证明极小支撑只有有限多个，当且仅当对每条严格递减序列，若每一步都能表示 \(x\)，则从交集也能表示 \(x\)。[第 269–272 行](https://github.com/the-omega-institute/trureturing/blob/5c046d2dd54967c70947e69795ed4f26663df650/D5/S3/Combinatorics/GroupWords/NathansonProblem10.lean#L269-L272) 的反例序列未指定交集。[第 335–336 行](https://github.com/the-omega-institute/trureturing/blob/5c046d2dd54967c70947e69795ed4f26663df650/D5/S3/Combinatorics/GroupWords/NathansonProblem10.lean#L335-L336) 的谱族也没有交集参数。因而须承认逐阶、逐乘积支撑判据的先例，仍需另证同一 \(C\) 下全部成败要求能同时实现。
- **逐次删除已有特例。** [van Doorn–Monticone–Tang 第 4 页引理 3.2](https://arxiv.org/pdf/2604.18869v2#page=4) 已对只缺一个阶数的特制半群每次删一个字母，其交集为指定吸收元的单点。其配套源码第 571–573 行的 `asdglobalH` 允许另选半群与交集。[Nathanson 第 4 定理](https://arxiv.org/pdf/2604.04781v3#page=6) 对补集无限的整数集也已给出按绝对值截去外部元素的构造。两者都未证明对任意给定的 \(S,C\)，可以为每个可实现谱分别选取一个可数无限外部集合，并按任意顺序逐个删除来实现该谱。
- **已知完整子类。** 整数空交集和单点见下列 SCOPE、TrureTuring 和 JuryBu 来源。Badalov 完整处理每个无限交换群中的特制通用交集。Wave 55.6 按目标选择整数交集。不能把这些特例本身列为待解。

### 日期与证据强度

[ProbXiv 的“已解决”记录](https://probxiv.com/problems/nathanson-product-intersection-sets) 于 2026-08-17 收录，指向 [v2 第 20 页第 10、11 题](https://arxiv.org/pdf/2604.04781v2#page=20)，对应 [v3 第 13 页第 11、12 题](https://arxiv.org/pdf/2604.04781v3#page=13)。它转述同一份全局分类，不另计为一份解答。原题和定理范围以原文及对应源码为准。预印本、代码提交、仓库自查和开放议题的日期分别按其记录理解，都不能单独证明同行评审状态或首次公开的时间。

复核时 [Nathanson](https://arxiv.org/abs/2604.04781) 与 [van Doorn–Monticone–Tang](https://arxiv.org/abs/2604.18869) 的版本表仍分别止于 v3 和 v2。除下文原检索外，再查 12 月 18 日以来的公开网页、论文全文和 GitHub 议题、拉取请求、提交与代码。对照 [OpenAlex 原题引文](https://api.openalex.org/works?filter=cites%3AW7151440504) 所列两项，仅有综述及全局分类。其索引漏收了已实际引用原题的 Badalov 稿，故引文计数只作线索。复核的 Wave、JuryBu、Badalov 作者说明和 loose-ends 文本与前次相同。GitHub 按路径查询历史仍限流。此次没有重编任何外部 Lean 项目。

## 原题与全局结果

Nathanson 的 [v3 提交记录](https://arxiv.org/abs/2604.04781v3) 为 2026-12-18，PDF 内页标注 12 月 21 日。[第 1–2 页](https://arxiv.org/pdf/2604.04781v3#page=1) 要求 \(Q\) 无限且不同成员有无穷多个，不要求指标到成员的映射为单射。第 1 页按子集定义，未排除空成员。[第 3 页](https://arxiv.org/pdf/2604.04781v3#page=3) 要求逐项递减且无穷多次发生变化。[v1](https://arxiv.org/pdf/2604.04781v1#page=3) 和 [v2](https://arxiv.org/pdf/2604.04781v2#page=3) 的第 5 题变为 v3 第 6 题，三版的一般族问题均为第 2 题。两题都预先指定交集。

| 日期 | 来源和可确认的覆盖范围 |
|---|---|
| 2026-01-02、03-15、04-22 | [Nathanson 早期论文 v3](https://arxiv.org/pdf/2512.23574v3#page=7) 研究递减族和集交与相邻阶蕴含。[Marques–Nathanson 定理 3–5](https://arxiv.org/pdf/2603.14510v1#page=3) 构造若干指定成功与失败的模式。[综述 v4 第 10、11 题](https://arxiv.org/pdf/2603.15556v4#page=8) 区分整数上的一般谱和单点交集。 |
| 2026-04-27 | [van Doorn–Monticone–Tang v2 第 1–2 页](https://arxiv.org/pdf/2604.18869v2#page=1) 定义允许半群随目标变化的全局谱族。定理 1.1、1.2 实现所有含 1 的谱，一般族条件为 \(\lvert Q\rvert\ge 2\)，没有规定像集无限。对于无限 \(Q\)，其递减构造重新编号也能给出无限像的一般族。主要区别在量词上，须保留给定的 \(S,C\)。 |
| 2026-12-02 | [Badalov 原稿及源码](https://doi.org/10.6084/m9.figshare.35188537.v1) 在每个无限交换群内先构造同一个 \(C\)，再对每个含 1 的目标谱选严格递减序列。这个 \(C\) 对所有目标通用。文末也说明含无限交换子群的群和任意无限指标的一般族。核查时 [Figshare 版本表](https://api.figshare.com/v2/articles/35188537/versions) 仅有 v1，另见[作者说明](https://eliasbadalov.github.io/fixed-group-sumset-intersection-spectra.html)。该文式 (1) 已计算其构造每一阶的公共和集。 |
| 至迟 2026-12-14 | [Wave 55.6 原文快照](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/c8b2d7e5e08431a2578289a9ef950f3b52c6ce8a/results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md) 在整数群中给任一含 1 的目标构造交集和严格递减序列。其基准坐标按失败阶设置，故失败阶有限时交集有限，这是从构造直接推出的。又核对了 [12 月 27 日版本](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e78d8b62832c5e3fa0bab2282661d02086fd5939/results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md)。首次提交日期未确定。 |

## 容易漏引的公开档案

1. **整数空交集。** SCOPE-Science 于 [2026-11-08 提交证明](https://github.com/SCOPE-Science/SCOPE2026/blob/a7a700d7bf71981f88e4fbcd8d485a72188b75a7/2026/11/08/classification-of-empty-core-integer-sumset-intersection-spectra--0fc09945c29e/RESULT.md)，严格递减时失败阶恰可取任意不含 1 的加法封闭集，允许空集。还能使正阶公共和集仅有空集和 \(\{0\}\) 两种。[11 月 17 日提交仓库核查](https://github.com/SCOPE-Science/SCOPE2026/commit/a89737c2a6b0e186a3df2d9e91dd0547d89b2f87)。对任意无限指标的一般族，必要性同样由加法得到，充分性由重编号得到。这一步是本次核查的推论。
2. **整数单点交集。** [TrureTuring #44736](https://github.com/the-omega-institute/trureturing/issues/44736) 创建于 2026-12-16，最后更新于 12 月 20 日。提纲给出全体正阶或从 1 开始的有限初始段，并用同余类实现。核查时仍为开放条目，不能当成已合并的 Lean 证明。[JuryBu 第 292 项](https://github.com/JuryBu/swarm_math/blob/c3f31d24669ed3f1ace28b0e2517220be5019e7f/results/292_nathanson_sumset_intersection_empty_and_singleton_spectra/README.md) 于 12 月 25 日提交，含空集、单点的文字证明。其标题下提及 v3 第 4 题，实际定理对应第 6 题两个特例。随附有限算例不承担全称证明。
3. **表示支撑。** [TrureTuring #46403](https://github.com/the-omega-institute/trureturing/pull/46403) 于 2026-12-22 合并。它处理 v3 第 10 题，以二元乘积有无穷多种表示及每个阶数、目标只有有限多个极小支撑为条件。支撑指表示里出现的不同字母组成的集合。[loose-ends 项目说明](https://github.com/73is37backwards/loose-ends/blob/5b03cb5498f7044258068c5160c41295735a2391/problems/nathanson_product_intersections/README.md) 确认相同结论。两者已用支撑和尾部构造研究跨交集的全阶成功性质。本稿另需固定 \(C\)，只看外部字母，并对指定成败组合同时选取见证。
4. **非负整数一般族。** [TrureTuring #46412](https://github.com/the-omega-institute/trureturing/pull/46412) 和 [#46417](https://github.com/the-omega-institute/trureturing/pull/46417) 于 2026-12-22 合并，依次回答 v3 第 13、14 题。后者给出所有含 1 的目标，交集随目标构造。前者从两个有限数字集出发，再添加超集，因此已经给出交集可选且有限时一般族实现任意有限目标的整数特例。[构造细节](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.html)
5. **题号近似的其他结果。** [#21352](https://github.com/the-omega-institute/trureturing/pull/21352) 于 2026-10-25 合并，处理 v2 第 9 题的非平凡谱存在性。[#27812](https://github.com/the-omega-institute/trureturing/pull/27812) 于 2026-11-07 合并，回答另一篇文章 2512.23574 的第 2 题，给出非极大非基反例。两者均没有逐个交集分类。

## 有限交集的代数先例

对有限整数交集平移使 \(\min C=0\)，记 \(d=\max C\)。若 \(h\) 阶失败而下一阶成功，取共同多余和 \(y\)，则 \(y\notin hC\) 且 \(y+C\subseteq(h+1)C\)，所以 \(0\le y\le hd\)。在由 \((c,1)\) 生成的半群 \(M\subseteq\mathbb N_0^2\) 中，\((y,h)\) 位于生成锥内却不属于 \(M\)，加任意非零半群元素后都进入 \(M\)。这种点称为伪 Frobenius 元素。[García-García、Ojeda、Rosales、Vigneron-Tenorio，2019-03-26，定理 6](https://arxiv.org/pdf/1903.11028#page=6) 已证此类元素有限。上述对应是本次核查的推导，因而整数情形恢复阶有界可从既有结果推出。该文处理非负整格中的半群，不能直接代替有挠群上的论证。一般交换群的逐个前缀可实现性、所有允许尾部的同时构造和有限分支条件仍需另证。

## 解析复杂性方面的邻近文献

- [Mazurkiewicz–Żeberski，2026-03-06 修订](https://arxiv.org/abs/2310.07693v4) 证明 Hindman 理想共解析完备。该理想由不包含某个无限集全部非空有限异项和的集合组成。有限和与树的编码已有先例。
- [Filipów–Kwela–Leonetti，2026-01-17](https://arxiv.org/abs/2601.12187) 通过选择序列实现全部非空解析集，研究的是特殊子序列的极限点集。
- [Bienvenu–Leonetti，2026-11-16](https://arxiv.org/abs/2611.21418) 考察非负整数集能否写成非平凡的 \(A+B\)，以及允许特定小改动的版本。这里被编码的是和集自身。

本稿固定同一个整数交集，编码对象为等式成立的阶数。若只说“所有含 1 的谱都可以出现”或“加法组合学中有非 Borel 的集合族”，都会丢失核心区别。建议表述为固定 \(C\) 后整个可实现谱族的复杂性，并明确通用截面用哪些阶数作自由变量、哪些由背景集固定。

## 检索范围与缺口

复查 arXiv 原文及全文检索、OpenAlex 检索和引文索引、DataCite、Zenodo、Figshare 版本、GitHub 代码、提交、议题及拉取请求。用四篇 arXiv 编号及标题，配合 sumset intersection、product intersection sets、Nathanson、finite/empty/singleton/common/prescribed core、fixed semigroup、complete analytic、non-Borel、universal sections、hereditary analytic、pseudo-Frobenius 等检索。DataCite 两组初次超时，重试成功。关键组合查询仅出现 Badalov、Marques–Nathanson 和 van Doorn–Monticone–Tang 的相关记录。GitHub 公开接口按文件查询历史时遇到限额，改以可读取的提交快照核查。搜索索引会漏收，仓库提交时间也未必等于首次公开日期。未覆盖未公开手稿、全部非英语来源和每一条未合并分支。公开仓库的自查记录不代表外部同行评审。
