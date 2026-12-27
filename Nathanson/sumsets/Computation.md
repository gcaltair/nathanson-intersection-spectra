# 有限交集的计算和核验

只处理无限交换群中**非空有限**的指定交集。空交集另见[完整分类](EmptyProof.zh.md)。下面的命令在本文件所在目录运行，使用 Python 3.10 以上的标准库。

## 读表

每一行的前缀从第 1 阶开始，1 表示成功，0 表示失败。成功指全部成员各自的和集取交后，恰好等于公共交集的和集。前缀右侧的三列依次表示第 6 题、第 2 题、忽略倍数限制后的上界。1 表示可行。上界可在加入一个整数直积因子后达到。

```sh
python3 spectra.py --example six
python3 spectra.py --example three
python3 spectra.py --integers 0,5,8,17,18,21
python3 spectra.py --integers 0,23,33,42,48,65,84,87,110,117,129 --omit 2,3
```

前三个例子在各自界内的三列前缀计数依次为 (12,14,16)、(12,16,16)、(14,14,14)。这不是整个谱族的大小。最后一个例子问能否恰好只在 2、3 阶失败，答案三列均否。有限阶核算输出见[计算日志](../verification/calculations.log)。

| 选项 | 对象 |
|---|---|
| 不加筛选选项 | 给出界 N 和所有以 1 起始的长度 N 前缀，允许的前缀结合尾部条件给出完整答案 |
| `--only 1,3` | 恰好只在 1、3 阶成功 |
| `--omit 2` | 恰好只在 2 阶失败 |
| `--bits 101` 或 `--prefix 3` | 只问前三阶，分别指定一个前缀或列出整张表 |
| `--bound` | 只求恢复界 |
| `--explain` | 对单个目标显示候选和或诊断，不能取代证明 |
| `--json` | 机器可读输出，三个布尔字段按名称读取 |

尾部条件是从 N 阶开始，某阶失败后所有更高阶均失败。N 本身失败时，不能再恢复。对有限交集，给定有限成功阶集合与只指定它的前缀所需的测试相同，因为可以在最后一个成功阶后截断。一般无限交集不享有这一推论。

## 输入的群

```sh
python3 spectra.py --moduli 20,2 --e 2 --points '0,0;1,0;19,0;7,1;9,1;18,1' --only 1,3 --explain
python3 spectra.py --example plane --bound
python3 spectra.py --integers=-5,-4,3,5 --bits 101 --json
```

坐标模数 0 表示整数，正数 m 表示模 m。点按分号分隔。若全是有限坐标且 e≥2，另含无穷多个模 e 循环群组成的直积，所列点在这些额外坐标上均为零。若全是有限坐标且未设 e，另含一个整数直积因子。出现整数坐标时只能用 e=0。程序平移到含零的交集，并除去各整数坐标的公因数。输出包含平移和缩放数据。这个输入方式只给出一类具体模型。任意抽象群还需要知道其有限倍数像等资料。

默认方法在有限生成部分为有限群时检查相邻和集相等，在只有一个变化的整数坐标时用区间界，其余用[标准表示算法](Toric.md)。可用 `--method coordinate` 选择通用坐标界。此界可能很大。完整表的行数随 N 指数增加，极小倍数集合和候选额外和的搜索也可能很慢。

## 复验范围

```sh
python3 check_spectra.py
python3 test_toric.py
python3 -m doctest toric.py
```

[通用有限判据论文](FiniteCores.pdf)定理 1.1 是程序依据。[ScalarDecide.lean](ScalarDecide.lean) 证明 Lean 中的有限算法确实等价于这两题的判据，包括失败时的逆向保证。[ScalarRunExamples.lean](ScalarRunExamples.lean) 的演算示例按第 2 题、第 6 题、上界顺序输出，前两列与 Python 读表顺序相反。该文件的 `#eval` 用于演示，定理不依赖它的输出。整数例的完整分类见 [IntegerJoin.lean](IntegerJoin.lean) 和 [IntegerEleven.lean](IntegerEleven.lean)。Python 程序另有 8,969 项数值比对和标准表示测试，程序本身没有逐行形式化。
