# 有限交集的显式恢复界及其最优性

固定无限交换群 $G$ 和非空有限交集 $C$。第 $h$ 阶成功指 $\bigcap_q hA_q=hC$。考察 [Nathanson 第 2 题与第 6 题](https://arxiv.org/pdf/2604.04781v3#page=2) 的两种族。一般族在任意给定的无限指标集上有无穷多个不同成员。递减序列有无穷多次严格缩小。

设存在正整数 $e$ 使 $E=e\cdot G=\{e\cdot g:g\in G\}$ 有限，且 $e$ 为这样的最小正整数。必有 $e\ge2$。写 $m=|E|$，$k=|C|-1$，令

$$
L=k(e-1)+e(m-1),\qquad N=\max\{2,e,L\}.
$$

**定理**　两题均有以下结论。

1. 从正阶 $h\ge L$ 起，一旦失败就永远失败。[一般族判据](IndexedFiniteProof.zh.md) 和 [递减序列判据](PrescribedProof.zh.md) 均可直接取上面的 $N$，不必另求恢复界。
2. 给定任意 $e\ge2,m\ge1,k\ge1$ 且 $L\ge3$，存在具有这三个参数的群和同一个交集，两题均可恰好只在第 $L-1$ 阶失败。故在此范围内，单凭这三个参数无法降低恢复界 $L$。

判据要求 $N\ge e$ 是为了读取第 $e$ 行。永久失败的结论只用 $L$。若 $k=0$，交集为单点，平移后每一阶普通和集都只有零，此时从第一阶起便没有恢复。若不存在具有有限像的正整数倍映射，本页公式不适用，原有限判据仍成立。

## 上界证明

任选 $a\in C$，同时平移 $-a$，使 $0\in C$。每个 $h$ 项和集只平移 $-h\cdot a$，不改变成功阶。下文 $hA$ 表示任取 $h$ 项求和，允许重复，$0A=\{0\}$。记 $\langle U\rangle$ 为 $U$ 中所有有限项和，包括空和。

证明一个更强的包含式。对任意 $D\subseteq E$ 和任意 $A\supseteq C$，若 $D\subseteq eA$，则

$$
\langle C\cup D\rangle\subseteq LA.
$$

取 $D'=D\cup(e\cdot C)$。它包含零，且 $D'\subseteq E\cap eA$。在 $\langle C\cup D\rangle$ 的任意表示中，每个非零 $c\in C$ 的出现次数除以 $e$，只保留余数。被取出的每组 $e$ 项合成 $D'$ 的一个元素。因此剩下的普通字母至多有 $k(e-1)$ 个，其余贡献属于 $\langle D'\rangle$。

从 $\{0\}$ 起反复加 $D'$，所得集合逐步扩大，始终包含于 $E$。相邻两步一旦相等，以后便永远相等。因此至多 $m-1$ 步就得到 $\langle D'\rangle$。每个 $D'$ 字母可用 $e$ 个 $A$ 字母替代，总项数至多为 $L$。补零即得包含式。

取 $A=C,D=\varnothing$ 可得 $LC=\langle C\rangle$。若 $h\ge L$ 且第 $h+1$ 阶成功，任一共同的 $h$ 项和补一个零便属于 $(h+1)C=hC$，故第 $h$ 阶也成功。一般族有限判据所需的额外包含式也已证明，把 $L$ 补零到 $N$ 即可。

## 不能改小的例子

给定定理第二项的参数，取

$$
G=\mathbb Z/(em)\mathbb Z\times(\mathbb Z/e\mathbb Z)^{\mathbb N}.
$$

令 $g$ 为首因子的单位向量，$a_1,\ldots,a_{k-1}$ 是后面不同坐标的单位向量。取

$$
C=\{0,g,a_1,\ldots,a_{k-1}\},\qquad
x=(em-1)\cdot g+\sum_{i=1}^{k-1}(e-1)\cdot a_i.
$$

$e$ 倍映射的像由 $e\cdot g$ 生成，恰有 $m$ 个元素。任意不被 $e$ 整除的倍数在后面的无穷多个坐标上仍给出无穷多个不同值，故最小倍数正是 $e$。

逐坐标比较可知，表示 $x$ 至少需要 $em-1$ 个 $g$ 和每种 $a_i$ 各 $e-1$ 个。所需最少项数为

$$
(em-1)+(k-1)(e-1)=L.
$$

令 $d=L-1\ge2$。把表 $T_h=hC$ 仅在第 $d$ 行增补 $x$。因为 $LC=\langle C\rangle$，任何使用 $x$ 并再加正项数的结果都落入相应的普通和集，特别地 $x+C\subseteq(d+1)C$ 且 $x+x\in(2d)C$。于是 $T_i+T_j\subseteq T_{i+j}$。

还要检查 [精确行定理](EmptyProof.zh.md) 第 2 节的倍数条件。普通和逐项取 $e$ 倍即可。对于 $x$ 有

$$
e\cdot x=(m-1)\cdot(e\cdot g)\in d(eC\cap E)\subseteq d(T_e\cap E).
$$

这里 $d\ge m-1$，且零与 $e\cdot g$ 均属于 $eC\cap E$。故存在严格递减序列，逐阶共同和集恰为 $T_h$。其交集为 $C$，唯一失败阶为 $L-1$。把序列重编号到任意无限指标集，允许重复并保留全部成员，即得一般族。

例如 $e=2,m=2,k=1$ 给出 $L=3$。在 $\mathbb Z/4\mathbb Z\times(\mathbb Z/2\mathbb Z)^{\mathbb N}$ 中取 $C=\{0,g\}$，此时 $x=3\cdot g$，唯一失败阶可以是 2。

## 形式核验

[ExplicitBound.lean](ExplicitBound.lean) 在 IndexedFiniteCore 后编译。saturation、permanent、explicit_bound 和 explicit_tests 分别证明加权长度估计、原交集上的永久失败规律、两项上界条件和保留原题指标的两种判据。[ExplicitBoundSharp.lean](ExplicitBoundSharp.lean) 还需 ExactRows。top_distance 给出最短长度，exact_top 给出每阶共同和集，sharp 证明任意上述参数的两题最优性。代码中的 $t=k-1$。

两个模块均通过 Lean 编译和 leanchecker 回放。主定理的公理清单只有 propext、Classical.choice、Quot.sound。该公式和最优性由本页直接证明，未核定历史优先权。
