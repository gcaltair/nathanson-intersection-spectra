# 一般集合族可用有限条严格递减序列代替

## 1. 定理

固定无限交换群 $G$ 和非空有限交集 $C$。令 $e$ 是使倍数像 $E=e\cdot G$ 有限的最小正整数，若不存在则令 $e=0$。写 $R=e\cdot C$。这里 $e\cdot C$ 只取每个字母自身的 $e$ 倍，$hC$ 则允许任取 $h$ 个字母求和。

对 [Nathanson 第 2 题](https://arxiv.org/html/2604.04781v3#S1)任意集合族 $(A_q)$，存在有限多条每步严格缩小的序列 $(L_{i,n})_n$，各条交集都恰为 $C$，且对每个正整数 $h$ 有
$$
\bigcap_q hA_q=hC\quad\Longleftrightarrow\quad
\bigcap_i\bigcap_n hL_{i,n}=hC.
$$
检验时须先对所有分支取交集。仅知道每条序列各自的成功阶，通常不足以判断左边。

分支可用一批满足 $R\subseteq D\subseteq E$、两两互不包含的集合 $D$ 标记，所以条数至多 $2^{|E\setminus R|}$。特别地，若 $E$ 比 $R$ 至多多一个元素，只需一条序列。此时第 2 题与[第 6 题](https://arxiv.org/html/2604.04781v3#S2)对这个指定交集的答案完全相同。这包括整数群、无限无挠交换群，以及有限域上的无限向量空间。

## 2. 证明

从原族出现的 $e\cdot A_q$ 中取按包含关系极小的那些 $D$。每个 $e\cdot A_q$ 都包含至少一个极小者，每个极小者也恰等于某个 $e\cdot A_q$。

先平移使 $0\in C$。所有倍数像一起平移，不改变包含关系。每个失败阶 $h$ 选定同一个 $w_h\in\bigcap_q hA_q\setminus hC$，其余阶取 $w_h=0$。对于每个 $D$ 定义
$$
Z_h=C\cup E\cup\{w_j:0\le j\le h\},\qquad
T_h=hZ_h\cap\bigcap_{q:\,D\subseteq e\cdot A_q} hA_q,
$$
另将 $T_1$ 缩为 $C$。这些行都有限并且 $T_i+T_j\subseteq T_{i+j}$。有 $D\subseteq T_e$，其中 $e=0$ 时两者都是 $\{0\}$，而 $e=1$ 不可能。每个 $w_h$ 在第 $h$ 行内。用一个满足 $e\cdot A_q=D$ 的集合来表示 $w_h$，可知
$$
e\cdot w_h\in hD\subseteq h(T_e\cap E).
$$
由[带倍数条件的拆分](PrescribedProof.zh.md)构造严格递减序列，使每个 $h\ge2$ 的 $w_h$ 始终出现，且所有始终出现的 $h$ 项和都在 $T_h$ 中。这便给出一个分支。平移回去后，全部分支保留原族的每个失败见证。因为每个原集合都由至少一个分支约束，也没有增加新的失败阶。

反过来，合并全部分支就能得到原题所需的一般集合族。换成任意无限指标集仍然可行，见[可数交集结论](IndexedProof.zh.md)。

## 3. 有时一条序列不够

用[十点例子](AmbientProof.zh.md)中的同一个 $G$，记 $D=f(C)$、$x=f(y)$、$u=g(y)$。递减序列已知不可能只在第 2 阶失败。一般族只需从以下两个集合出发
$$
D\cup\{x\},\qquad D\cup\{u,x-u\}.
$$
第二阶的共同额外和为 $x$。若一个和在两个集合中都有表示，则其第二个群分量为零。在第二个集合的表示中，设 $u$ 和 $x-u$ 分别用了 $i,j$ 次，必有 $i\cdot u=j\cdot u$。由于两个嵌入都单射，$i\cdot x=j\cdot x$。因此这 $i+j$ 项的贡献正好是 $\min(i,j)\cdot x$，可以把 $x$ 看作一个耗费两项的和，其余位置补零。

将 $hD$ 只在第二行增补 $x$ 后，表对加法封闭。这就证明共同的 $h$ 项和在 $h\ne2$ 时一定属于 $hD$，也证明两集合的交集恰为 $D$。最后按[一般判据](IndexedProof.zh.md)加入无穷多个只缺一个点的超集，满足原题对互异集合数的要求。

## 4. 形式核验

[ChainCompression.lean](ChainCompression.lean) 中的 `antichain_criterion`、`one_missing`、`regular_equal` 分别给出有限分支、至多缺一个倍数和一般正整数倍映射只有无限像或零像的情形。条数界在代码中以有限且互不包含的标记表达。[IndexedExample.lean](IndexedExample.lean) 中的 `indexed_gap` 证明第 3 节反例。分别在 [PrescribedCore.lean](PrescribedCore.lean)、[AmbientExample.lean](AmbientExample.lean) 后编译。两文件均通过 Lean 4.37.1 和 `leanchecker` 回放，所列定理只依赖三个标准公理。文献背景和核验范围见[无限交换群专篇](AbelianProof.zh.md)。
