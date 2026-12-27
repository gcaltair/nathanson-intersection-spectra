# 八点整数交集的完整分类与交运算反例

## 结论

设 \(d\ge2\)，定义

\[
t=2d+1,\quad m=2d+3,\quad n=(d+1)m+d+3=(d+2)m-d,\quad D=m+1+n,
\]
\[
C=\{0,1\}+\{0,m\}+\{0,n\}\subset\mathbb Z.
\]

这是八个不同的整数。对一族集合 \(A_q\) 固定 \(\bigcap_q A_q=C\)。当 \(\bigcap_q hA_q=hC\) 时称正整数 \(h\) 为成功阶，其中 \(hA\) 表示从 \(A\) 中取 \(h\) 个元素相加的所有结果，允许重复。成功阶组成的集合称为谱。

**定理**　下列两种指标条件得到同一类谱。一种是任意预先给定的无限指标集 \(Q\)，要求 \(A_q\) 中有无穷多个互不相同的集合。另一种是自然数编号的递减序列，要求有无穷次严格减小。集合 \(X\subseteq\mathbb N\) 是这样的谱，当且仅当

1. \(0\notin X,\ 1\in X\)。
2. 从 \(t+1\) 开始，一旦失败，以后永远失败。
3. 若 \(1<h<l\le t,\ h\notin X,\ l\in X\)，则 \(h=d\) 或 \(h=d+1\)。
4. 若 \(t\in X\)，则 \(d\in X\) 或 \(d+1\in X\)。

这给出了 Nathanson 第 2、6 题在上述指定整数交集上的同一个显式答案。条件 2 允许 \(t\) 失败而 \(t+1\) 成功。

## 对交运算的影响

记 \(E_a=\mathbb N_{>0}\setminus\{a\}\)。\(E_d,E_{d+1}\) 分别可实现，其交 \(W=E_d\cap E_{d+1}\) 违反条件 4。把三个谱都截到 \([1,t]\) 结论照旧。当 \(d=2\) 时，

\[
C=\{0,1,7,8,26,27,33,34\},\qquad
\{1,3,4,5\}\cap\{1,2,4,5\}=\{1,4,5\}.
\]

左侧两个谱可以实现，右侧不能。任取两个阶，都存在一个合法谱在这两个位置上和 \(W\) 完全一致。若两个位置恰为 \(d,d+1\)，可取 \(W\setminus\{t\}\)。其余情形可取 \(E_d,E_{d+1}\) 之一。故即使同时检查所有只涉及至多两个位置的必要条件，仍无法判定整个谱。这个结论也适用于截断的有限谱。

任意非空谱族的并仍是谱。任意非空谱族的交是谱，当且仅当该交满足条件 4。前者由逐项检查得出，后者因为条件 1 至 3 由任意非空交保持。

## 几何引理

固定 \(C\)，有

\[
hC=\{im+j+kn:0\le i,j,k\le h,\ i,j,k\in\mathbb Z\}.
\]

每个坐标可独立选择。若 \(h\ge t+1=m-1\)，先让 \(j\) 变化得到的区间在各个 \(i\) 处相接，再利用 \(n\le h(m+1)+1\) 将各个 \(k\) 处的区间相接。因此 \(hC=[0,hD]\cap\mathbb Z\)。此外，\(hC\) 关于中点对称，任意 \(x\in hC\) 都有 \(hD-x\in hC\)。

设
\[
U=(d+1)m,\qquad V=n-1,\qquad Z=U-1.
\]

对每个 \(h<l\le t\)，满足 \(x+(l-h)C\subseteq lC\) 且 \(x\notin hC\) 的整数 \(x\) 恰为

| 阶 \(h\) | 所有可能的 \(x\) |
|---|---|
| \(d\) | \(U+kn,\ 0\le k<d\) |
| \(d+1\) | \(V+kn,\ 0\le k<d+1\) |
| 其他阶 | 无 |

**必要性**　先在包含关系的两边加上 \((t-l)C\)，得到 \(x+(t-h)C\subseteq tC\)，于是 \(0\le x\le hD\)。

在 \(tC\) 中，模 \(n\) 余 \(Z\) 的数全部缺失。事实上 \(0\le im+j\le t(m+1)<Z+n\)，而 \(Z=dm+(m-1)\) 无法由 \(j\le t=m-2\) 表示。同理，所有 \(im+(m-1)\) 在 \(0\le i\le d\) 时均小于 \(n\) 且不在 \(tC\)。

先假定 \(x<(h+1)n\)，按先除 \(n\) 再除 \(m\) 的方式写为
\[
x=kn+im+j,\quad 0\le k\le h,\quad 0\le im+j<n,\quad 0\le j<m.
\]
则 \(0\le i\le d+1\)。令 \(q=t-h\)。若能找到 \(0\le\alpha,\beta\le q\) 使 \((i+\alpha)m+j+\beta=Z\) 或 \(Z+n\)，则加上 \(\alpha m+\beta\in qC\) 就产生矛盾。利用
\[
Z=dm+m-1,\qquad Z+n=(2d+2)m+d+2
\]
可分情形验证。

* 若 \(i=d+1\)，则 \(j\le d+2\)。当 \(h\le d\) 时，取 \((\alpha,\beta)=(d+1,d+2-j)\) 即可，唯一例外为 \(h=d,j=0\)。当 \(h\ge d+1\) 时，除 \(h=d+1,j=d+2\) 外，已有 \(i,j\le h\)。这两个例外分别给出 \(U+kn,V+kn\)。
* 若 \(i\le d,j\le h\)，则 \(i\le h\) 时已有 \(x\in hC\)。当 \(i>h\) 时取 \((2d+2-i,d+2-j)\)。
* 若 \(i\le d,j>h\)，当 \(h\le i+d+1\) 时取 \((d-i,m-1-j)\)。若 \(h>i+d+1\) 且 \(k\ge1\)，利用 \(n=(d+2)m-d\)，可将三个坐标改为 \(i+d+2,j-d,k-1\)，都落在 \([0,h]\)。若 \(k=0\)，加上 \(m-1-j\in qC\) 会落在上面排除的 \(im+(m-1)\)。

两个例外都满足 \(k<h\)，因为 \(U>d(m+1)\)、\(V>(d+1)(m+1)\) 且 \(x\le hD\)。

若 \(x\ge(h+1)n\)，则 \(h(m+1)\ge n>(d+1)(m+1)\)，故 \(h>d+1\)。由 \(t(m+1)<2n\) 知 \(0\le hD-x<n\)。对称性保证 \(hD-x+(t-h)C\subseteq tC\)。于是上面的结论适用于 \(hD-x\)，而这时不可能是两个例外，故 \(x\in hC\)。

**充分性**　两个候选值的余数均大于对应的 \(h(m+1)\) 且小于 \(n\)，所以不在 \(hC\)。对每个候选值 \(x\)，都有
\[
x+C\subseteq(h+1)C,\qquad 2x\in (2h)C.
\]
对 \(U+kn\)，加上含 \(m\) 的顶点时使用 \(U+m=n+d\)。对 \(V+kn\)，加上含 \(1\) 的顶点时使用 \(V+1=n\)。其余顶点直接由坐标表示处理。二倍关系由
\[
2U=n+dm+d,\qquad 2V=n+(d+1)m+d+1
\]
给出。一次吸收后继续加上 \((l-h-1)C\)，即得所需包含关系。

## 定理证明

**必要性**　阶 \(1\) 自动成功。若 \(h\) 失败而 \(l>h\) 成功，取共同的额外和 \(x\in\bigcap_q hA_q\setminus hC\)，则 \(x+(l-h)C\subseteq lC\)，从而 \(0\le x\le hD\)。当 \(h\ge t+1\) 时这与区间填满矛盾。当 \(l\le t\) 时，几何引理给出条件 3。若 \(t\) 成功而 \(d,d+1\) 同时失败，取对应的两个额外和。其和为
\[
U+kn+V+k'n=Z+(k+k'+1)n.
\]
这个数属于所有 \(tA_q\)，却不属于 \(tC\)，故条件 4 必要。

**充分性**　这里使用已有的标量为零的整数有限判据，即 Lean 中的 Strip.criterion。前面证明 \(h\ge t+1\) 时 \(hC=[0,hD]\cap\mathbb Z\)，因此若 \(x+C\subseteq(h+1)C\)，只需检验 \(x+0,x+D\) 就能推出 \(x\in hC\)。这保证判据可在 \(t+1\) 处截断。

判据要求给每个不超过最后一个待检成功阶的失败阶 \(h>1\) 选一个额外值 \(w_h\notin hC\)，并验证把所有 \((1,c)\) 与这些 \((h,w_h)\) 按坐标相加时，在每个待检成功阶 \(l\) 不会产生 \(lC\) 以外的数。对 \(2\le h\le t\) 取
\[
w_h=\begin{cases}
U & h=d,\\
V & h=d+1,\\
h+1 & \text{其他情形}.
\end{cases}
\]
其余无须使用的值置零。第三种取法可行，因为 \(h<h+1<m\)，故 \(h+1\notin hC\)。所有请求值都在 \([0,hD]\) 中，所以总阶为 \(t+1\) 时必为普通和。

固定成功阶 \(l\le t\)。由条件 3，参与计算的失败阶只能是 \(d,d+1\)。同类额外值出现两次即可化为普通和，额外值与正阶普通和相加亦可化为普通和。异类额外值同时出现时总阶至少为 \(t\)，故只能是 \(l=t\)，而条件 4 已排除这种情况。于是归纳可知总阶不超过 \(l\) 的每个和，若不是普通和，只可能是某个单独的失败请求。成功阶 \(l\) 不会出现这种情形。这完成有限判据的验证，条件 2 处理余下各阶。

## Lean 对照

所有新定理在 AbelianSpectra.Cube 命名空间内。按表中顺序编译，首个模块依赖 StripSpectra、SingleFailure 和 Mathlib。

| 模块 | 主要定理 |
|---|---|
| CubeGeometry.lean | vertices_eq、vertices_card、box、full、cutoff、forbidden |
| CubeObstruction.lean | hidden_iff、goodU、goodV、clash |
| CubeSpectrum.lean | necessary、sufficient、classification |
| CubeConsequences.lean | Law.union、Law.intersection、pairwise、pairwise_cut、nonclosure、eight_points |

四个模块均经 Lean 单线程编译，启用警告视为错误。所打印的定理只使用 propext、Classical.choice、Quot.sound 三条标准公理。本笔记不主张该例在交集基数上最小，也不据形式化结果断言文献首创。
