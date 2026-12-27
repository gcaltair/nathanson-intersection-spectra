# 公共交集为空时的完整分类

固定无限交换群 $G$。给定正整数集合 $X$，问它能否恰好是满足 $\bigcap_q hA_q=h(\bigcap_q A_q)$ 的阶数集合，要求 $\bigcap_q A_q=\varnothing$。这里 $hA$ 为取 $h$ 项的和集，允许重复，约定 $0A=\{0\}$。记
$$
F=\{0\}\cup\{h\ge1:h\notin X\}.
$$
所以正整数 $h$ 在 $F$ 中恰好表示某个和在所有集合的 $h$ 项和集中出现。令 $e$ 是使 $E=e\cdot G$ 有限的最小正整数，若不存在则取 $e=0$。点乘表示同一个元素的倍数，因而 $e\cdot G=\{e\cdot x:x\in G\}$。

## 1. 两个答案

**[第 6 题，递减序列](https://arxiv.org/html/2604.04781v3#S2)**　要求无穷多次严格缩小。充要条件为
$$
1\notin F,\qquad F+F\subseteq F,\qquad e\in F.
$$
可以要求每一步都严格缩小。特别地，$e=0$ 时最后一个条件自动满足。

**[第 2 题，任意无限指标集上的一般族](https://arxiv.org/html/2604.04781v3#S1)**　要求无穷多个互异集合。仍要满足 $1\notin F$ 和 $F+F\subseteq F$。在此基础上，若 $F=\{0\}$ 则可以实现。其余情况的充要条件如下。

在有限群 $E$ 中选非空的一批非空子集 $D$，记为 $\mathcal D$。令
$$
H=\{j\ge0:\ \bigcap_{D\in\mathcal D} jD\ne\varnothing\}.
$$
至少有一种选择应满足
$$
\boxed{\qquad e\cdot H\subseteq F\subseteq H.\qquad}
$$
左边是 $\{ej:j\in H\}$。所以空交集的答案只依赖于 $e$ 和有限群 $E$。当 $e=0$，取 $\mathcal D=\{\{0\}\}$ 即可。若 $e>0$，可枚举有限多批 $\mathcal D$。每个 $H$ 的取值由有限状态决定，因为所有 $jD$ 都在 $E$ 中，由 $jD+D$ 得到下一步，同时记录所有 $D$ 的当前和集，状态重复后便循环。方框条件仍然是对整个给定目标 $F$ 的要求。

**例**　取 $G=\mathbb Z/4\times (\mathbb Z/2)^{\mathbb N}$。此处 $e=2$，$E$ 只有两个元素。若 $\mathcal D$ 包含两个不同的单点集，则 $H$ 为全体非负偶数，否则 $H$ 为全体非负整数。一般族可使 $F$ 恰为 4 的倍数，递减序列做不到。对前者，从 $\{0\}$ 与 $\{x\}$ 出发，其中 $x$ 的阶为 4，再按[一般族的扩充方法](IndexedProof.zh.md)补入无穷多个互异集合。

## 2. 一个更强的定理，直接实现每阶的全部和

对任意逐行有限的表 $T_0,T_1,\ldots\subseteq G$，包括 $T_1$ 为空的情形，存在严格递减序列使
$$
T_h=\bigcap_q hA_q\qquad(h\ge0)
$$
当且仅当以下四个条件成立。

1. $T_0=\{0\}$。
2. $T_i+T_j\subseteq T_{i+j}$。
3. $T_e\cap E\ne\varnothing$。
4. 对每一行的每个 $x\in T_h$，有 $e\cdot x\in h(T_e\cap E)$。

必要性来自拼接表示，以及有限倍数像的最终稳定。具体地，排除所有 $E\setminus T_e$ 中的元素后，尚存字母的 $e$ 倍全部落入 $T_e$。每一步非空，所以第三项成立。对 $x$ 在这一步的一次表示逐项取 $e$ 倍就得到第四项。

充分性采用[带倍数条件的拆分](PrescribedProof.zh.md)第 5 节的方法。这里有两处需要保留准确的项数。

* 不能假定 $0\in T_1$。在保护前 $n$ 阶时，把用于限制旧贡献的 $T_n$ 换成有限并 $\bigcup_{j\le n}T_j$。把零加入旧字母的有限禁集，便能用补零来记账。零无需放入实际集合。拆分归纳得到的等式仍是精确的 $hd+j=k$。
* 轮流安排每个 $(h,x)$，其中 $h\ge2$、$x\in T_h$，每对出现无穷多次。空位仍须新选一个字母。固定 $v$ 满足 $e\cdot v\in T_e$，在 $v+\ker e$ 中用有限避让法选 $u$。当 $k\le n$ 且 $k\cdot u$ 落入保护区时，$k$ 必为 $e$ 的倍数，故 $k\cdot u\in T_k$。若 $e=0$，这意味着 $k=0$。

按[通用拆分构造](AbelianProof.zh.md)第 3 节从后向前处理，始终出现的每个 $h$ 项和都在 $T_h$。反过来，轮流安排保证了所有要求的和始终出现。每步所选的新字母不会重现，所以序列严格缩小。

第 6 题的空交集答案随即得到。失败阶的和可拼接，第一阶必成功，有限倍数像的稳定迫使 $e\in F$。反过来，令 $T_h=\{0\}$ 当 $h\in F$，其余行为空，逐项检验上面四个条件即可。

## 3. 一般族的必要性

若有正阶失败，则每个 $A_q$ 非空。取 $\mathcal D=\{e\cdot A_q:q\in Q\}$。某个共同出现的 $h$ 项和取 $e$ 倍，便得到所有 $hD$ 的共同元素，故 $F\subseteq H$。如果所有 $jD$ 中有一个共同元素，就把每个字母还原成 $e$ 个相同字母之和，得到共同的 $ej$ 项和，故 $e\cdot H\subseteq F$。拼接表示给出 $F$ 的加法封闭性。

若没有正阶失败，允许一项为空，加入无穷多个互异集合即可实现。下文考虑有正阶失败的情形。

## 4. 一般族的充分性

$e=0$ 时第 6 题的构造已经足够。以下设 $e>0$，于是 $e\ge2$。

对每个正的 $h\in F$，取共同值 $r_h\in\bigcap_D hD$，选 $w_h$ 满足 $e\cdot w_h=r_h$。选取时还要求一个独立性条件。若
$$
i\cdot w_h+a=j\cdot w_h+b,
$$
其中 $a,b$ 是由 $E$ 和先前选过的 $w$ 生成的有限项和，则 $i\equiv j\pmod e$。

这是可行的。先前的所有和只有有限个，理由见[有限判据](IndexedFiniteProof.zh.md)第 1 节。把 $i,j$ 除以 $e$ 取余，倍数部分可并入旧和，因为 $r_h\in E$。对剩下的有限种余数与有限多个差，在指定陪集中用[有限避让法](PrescribedProof.zh.md)即可。两个不同余数在 $\ker e$ 上的倍数映射不相同，否则更小的正倍数已有有限像。

对每个 $D$ 造一张表。把 $(e,d)$（$d\in D$）以及 $(h,w_h)$（$h\in F$，$h>0$）作为生成元。任取有限项相加，允许空和。第一坐标为 $k$ 的结果，其第二坐标组成 $T_{D,k}$。每行有限，第一行为空。表对加法封闭且包含第 $e$ 行的 $D$。每个生成元的第二坐标取 $e$ 倍后都能按所需项数用 $D$ 表示，故全部生成的元素也满足此条件。由第 2 节，每张表均可精确实现。

还要证明这些表的第 $k$ 行有公共元素恰当 $k\in F$。充分性由共同的生成元给出。反过来，设各表有共同元素 $x$。分别选一份表示。按 $h$ 从大到小消去各个 $w_h$。对当前最大的 $h$，独立性条件表明各份表示中 $w_h$ 出现的次数都有同一余数 $s$。各份一起去掉 $s$ 份，减少的长度为 $hs\in F$。每份表示中剩余的 $w_h$ 按每 $e$ 个一组，换成 $h$ 个来自 $D$ 的字母，这些字母各记长度 $e$。由于 $e\cdot w_h\in hD$，值和总长度均保持不变。依次处理完，只剩第一坐标为 $e$ 的生成元。此时公共值来自某个 $j\in H$，剩余长度为 $ej\in F$。加回此前去掉的长度，得到 $k\in F$。

最后合并这些严格递减序列，按[一般指标集结论](IndexedProof.zh.md)转到给定的无限指标集，就完成了构造。

## 5. 核验与先例

[ExactRows.lean](ExactRows.lean) 的 `finite_rows` 与 `empty_chain` 分别对应精确表定理和递减答案。它在 [PrescribedCore.lean](PrescribedCore.lean) 之后编译。[EmptyIndexed.lean](EmptyIndexed.lean) 还需 [IndexedFiniteCore.lean](IndexedFiniteCore.lean)，其中 `empty_indexed`、`free_exists`、`common_full` 对应一般族答案、独立提升与共同长度证明。公式中的 $F$ 由 Lean 的 `¬ X h` 表示，并要求 `¬ X 0`。代码给出有限候选集与整个目标上的等价条件。上面的有限状态观察和具体四阶例子作为直接推论说明。

两个文件均通过 Lean 4.37.1 编译和 `leanchecker` 回放，所列定理只依赖三个标准公理。整数群中递减序列的空交集情形已有 [JuryBu 第 292 项](https://github.com/JuryBu/swarm_math/tree/c3f31d24669ed3f1ace28b0e2517220be5019e7f/results/292_nathanson_sumset_intersection_empty_and_singleton_spectra)的公开证明。允许选择通用非空交集的群上构造见 [Badalov 预印本](https://doi.org/10.6084/m9.figshare.35188537)。这两项与这里任意无限交换群的精确表定理、空交集和一般族的有限群条件有不同范围。公开检索未见相同的完整结果，不保证首创性，其他相关文献见[整数专篇](Proof.zh.md)。
