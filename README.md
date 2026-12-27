# Intersection spectra with prescribed intersection and their complexity in ℤ

**[Read the preprint · 预印本 PDF](Preprint/PrescribedIntersections.pdf)** · [LaTeX](Preprint/PrescribedIntersections.tex) · [中文研究导读](Nathanson/README.md) · [Lean 4](Nathanson/sumsets/OriginalFormulation.lean) · [Verification log](Nathanson/verification/sumsets.log)

This repository accompanies a study of Problems 2 and 6 in [Nathanson's paper, version 3](https://arxiv.org/abs/2604.04781v3). For a fixed semigroup and a prescribed intersection, which positive integers can occur together as the orders at which taking products commutes with taking the intersection? The paper gives necessary and sufficient conditions. In general, the criteria may involve infinite sets.

研究对象是固定半群中交集已指定的一族集合。对每个正整数 h，比较“先取交集再做 h 重乘积”和“先分别做 h 重乘积再取交集”。两者相等的全部 h 构成这族集合的谱。论文研究哪些谱可以实现。

| 原题 | 预印本 | Lean 中的对应定理 |
| --- | --- | --- |
| 第 2 题 · 无限指标族，含无限多个不同成员 | 定理 3.2，第 4 页 · 着色判据 | [Nathanson.problem_two](Nathanson/sumsets/OriginalFormulation.lean#L162-L168) |
| 第 6 题 · 递减且发生无限次严格变化的序列 | 定理 2.1，第 3 页 · 匹配判据 | [Nathanson.problem_six](Nathanson/sumsets/OriginalFormulation.lean#L170-L180) |

[逐项对照原题](Nathanson/sumsets/final_correspondence.md) · [文献与原创性核查](Nathanson/sumsets/nathanson_priority.md) · [独立检索记录](Nathanson/sumsets/independent_nathanson.md) · [数值计算指南](Nathanson/sumsets/Computation.md)

## Research archive · 研究档案

The [Preprint](Preprint/) directory contains the current unsigned manuscript and its editable source. The [Nathanson](Nathanson/) directory preserves the original verification package, including the earlier typesetting of the main paper, the six companion papers below, 138 Lean modules, research notes, calculation scripts and verification logs. Each PDF has a matching LaTeX source.

- [无限交换群中的有限交集](Nathanson/sumsets/FiniteCores.pdf) · [区分两题的六点例子](Nathanson/sumsets/SixPoint.pdf) · [整数中的交集](Nathanson/sumsets/IntegerCores.pdf)
- [两类谱族的联合分类](Nathanson/sumsets/JointSpectra.pdf) · [指标集的大小](Nathanson/sumsets/IndexCardinals.pdf) · [非交换群中的构造](Nathanson/sumsets/NoncommutingCore.pdf)

## Verification · 复核

Run these commands from the repository root to check the files against the recorded hashes and the archived Lean log.

~~~sh
shasum -a 256 -c SHA256SUMS
cd Nathanson
shasum -a 256 -c SHA256SUMS
python3 verify_log.py
~~~

For a fresh build and kernel replay, continue in the Nathanson directory with Lean 4.37.1, Lake, Git and Python 3.10 or later. See the [reproduction guide](Nathanson/README.md) for the pinned mathlib version, local build options and the verification scope of each paper.

~~~sh
lake update
lake exe cache get $(python3 check.py sumsets --imports)
lake env python3 check.py sumsets --replay
~~~

**Status** · The preprint has not undergone external peer review. Lean checks the formal statements and proofs. Historical priority and the interpretation of the original questions require independent assessment.
