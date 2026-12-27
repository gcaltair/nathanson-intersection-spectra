# 一个固定的有限对称生成集能实现所有谱

设 $A^h$ 为从 $A$ 取恰好 $h$ 个元素按顺序相乘得到的集合，允许重复。以下给出 [Nathanson 第 2、6 题](https://arxiv.org/pdf/2604.04781v3#page=2) 的一个固定非交换群实例。对每个含 $1$ 的正整数集 $X$，都能取一列逐步真降的 $A_q$，交集恰为下面同一个 $C$，且

$$
\bigcap_q A_q^h=
\begin{cases}
C^h,& h\in X,\\
C^h\sqcup\{w_h\},& h\notin X.
\end{cases}
$$

这里 $h\ge1$，符号 $\sqcup$ 表示两部分不相交。每个失败阶只多出一个元素，且 $w_h$ 与 $X$ 无关。任意无限指标集 $Q$ 都可通过满射 $Q\to\mathbb N$ 重编这列，保留无穷多个不同成员和全部等式。反过来，$1$ 阶必成立。因此两题在这对 $(G,C)$ 上的答案恰为所有含 $1$ 的正整数集。

## 群和交集

整数线上每个位置有一盏可开关的灯，初始全灭，移动者从 $0$ 出发。一步可选在出发点切换灯，移动 $d\in\{-2,-1,0,1,2\}$，再任选是否切换到达点的灯。两次操作独立。令 $B$ 为这组动作，$L$ 为它们生成的群。状态 $(p,f)$ 记录终点和亮灯指示函数，乘法是

$$
(p,f)(r,g)=(p+r,\ f+g(\,\cdot-p)),
$$

其中灯值按模 $2$ 相加。有限次移动只能点亮有限多盏灯，反之可逐一访问这些位置再到终点。先右移一格再切换灯，与先切换再右移一格，所得状态不同。

取 $G=L\times\mathbb Z^2$，$D=\{(0,0),(\pm1,0),(0,\pm1)\}$，$C=B\times D$。四个非零位移各有四种切换，零位移仅有两种结果，故 $|C|=18\times5=90$。$C$ 含单位元，对取逆封闭，并生成 $G$。

## 为什么多出的元素相互兼容

$h\ge2$ 时令 $v_h$ 为终点 $0$、只亮 $-1,h-1$ 两灯的状态，令 $w_h=(v_h,0,0)$。设 $r(s)=\lceil |s|/2\rceil$。闭路必须访问两个灯位，按任一顺序所需步数至少为
$1+r(h)+r(h-1)=h+1$，且沿这三段走即可达到。故 $v_h\notin B^h$。

若再右乘一步，位移为 $d\ge0$ 时走 $0,-1,h-1,d$，否则走 $0,h-1,-1,d$，并按需在首尾切换。零长段也可用一步切换。最后一段分别至多用 $r(h-1)$ 步或一步，故总步数至多 $h+1$。$v_h$ 自逆且 $B$ 对称，所以左乘同样成立。两个例外相乘时，$-1$ 处的切换抵消。走 $0,h-1,k-1,0$，每段用 $\max(1,r(s))$ 步，共至多 $h+k$ 步。单位元可补齐长度。

## 如何同时控制无穷多个阶

选 $m_n\ge2$ 使每个不小于 $2$ 的阶数反复出现。例如 $n=(a+b)^2+a$ 时取 $m_n=a+2$，其余取 $2$。从 $n=0$ 开始，令 $t_0=4$，$t_{n+1}=t_n^3$。第 $q$ 项在 $C$ 上加入所有 $n\ge q$ 的

$$
u_n=(1,1,t_n),\qquad
z_n=(v_{m_n},1-m_n,(1-m_n)t_n)\quad\text{仅当 }m_n\notin X.
$$

$u_q$ 在下一项消失，故逐步真降。若 $h\notin X$，每项都能选 $m_n=h$ 并取 $u_n^{h-1}z_n=w_h$。

反向固定一个在各项中都有 $h$ 项表示的 $(g,a,b)$。称来自 $C$ 的因子为普通字母。把普通字母、$u_n$、$z_n$ 分别计作 $1,0,m_n$ 步，总数记为 $k$。普通字母的两个整数坐标分别求和，记为 $i,j$。由 $2^q\mid t_n$、$3^q\mid t_n-1$（$n\ge q$，由立方递推归纳）可得

$$
a-i+k=h,\qquad 2^q\mid b-j,\qquad 3^q\mid (b-j)-(a-i).
$$

$(i,j)$ 只有有限种可能，故取足够大的 $q$ 即迫使 $(i,j)=(a,b)$、$k=h$。忽略 $u_n$ 的单位元坐标后，只要有普通字母，就能用上面的左右乘估计逐个吸收相邻例外。若全为例外且至少两个，先合并前两个再吸收余下的。此时 $g\in B^h$，而 $(a,b)\in hD$，所以原元素在 $C^h$ 中。仅剩一个例外时没有普通字母，故 $a=b=0$，该元素恰为 $w_h$，且 $h\notin X$。这也证明一阶交集恰为 $C$。

## 核验与范围

- [NoncommMain.lean](NoncommMain.lean) 的 `problem_six_fixed`、`problem_two_fixed` 直接使用原题集合定义。`family_strict`、`family_core`、`family_spectrum`、`unique_extra`、`indexed_exact` 给出上述加强，`group_fg` 证明有限生成。
- [NoncommGroup.lean](NoncommGroup.lean) 的 `gen_finite`、`gen_unit`、`gen_symm`、`gen_all`、`gen_noncommute` 验证群和交集的性质。90 是上文的手工计数。步数估计见 [NoncommRoute.lean](NoncommRoute.lean) 和 [NoncommVisits.lean](NoncommVisits.lean)，唯一性见 [NoncommExact.lean](NoncommExact.lean) 的 `exact_stage`。
- 例如可取全部奇数阶。由 [AbelianSpectra.lean](AbelianSpectra.lean) 的 `positive_shape`，交换群中的非空有限交集只能产生有限谱或补集有限的谱。这个实例说明该限制不能推广到所有有限生成群。其他非交换群、其他给定交集仍需分别分析。
- 点灯群中乘一个生成元后最短字长不增的现象已有研究，见 [Cleary 与 Taback](https://arxiv.org/abs/math/0309344)。这里直接证明所用动作、每一长度和成对相乘的估计。未确认本构造的首创性。
