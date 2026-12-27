# Intersection spectra with prescribed intersection and their complexity in ℤ

**[Preprint (PDF)](Preprint/PrescribedIntersections.pdf)** · [LaTeX source](Preprint/PrescribedIntersections.tex) · [Lean 4 formalization](Nathanson/sumsets/OriginalFormulation.lean) · [Verification log](Nathanson/verification/sumsets.log)

Fix a semigroup and a family of subsets with prescribed intersection $C$. Its *intersection spectrum* consists of the positive integers $h$ for which taking $h$-fold products commutes with taking the intersection.

$$
H((A_q)_{q\in Q}) = \left\lbrace h \geq 1 \mid C^h = \bigcap_{q\in Q} A_q^h \right\rbrace.
$$

The preprint gives necessary and sufficient conditions for a set of orders to occur as a spectrum in [Nathanson's Problems 2 and 6](https://arxiv.org/abs/2604.04781v3). It also constructs a single infinite subset of the integers for which both families of realizable spectra coincide and are complete analytic.

| Problem | Criterion | Lean theorem |
| --- | --- | --- |
| 2. Infinite indexed families with infinitely many distinct members | Coloring, Theorem 3.2 | [Nathanson.problem_two](Nathanson/sumsets/OriginalFormulation.lean#L162-L168) |
| 6. Decreasing sequences with infinitely many strict changes | Matching numbers, Theorem 2.1 | [Nathanson.problem_six](Nathanson/sumsets/OriginalFormulation.lean#L170-L180) |

## Supplementary papers

| Title | Files |
| --- | --- |
| Intersection spectra of finite sets in infinite abelian groups | [PDF](Preprint/FiniteCores.pdf) · [TeX](Preprint/FiniteCores.tex) |
| Sumset intersection spectra of six points | [PDF](Preprint/SixPoint.pdf) · [TeX](Preprint/SixPoint.tex) |
| Sumset intersections with a prescribed finite set of integers | [PDF](Preprint/IntegerCores.pdf) · [TeX](Preprint/IntegerCores.tex) |
| Which pairs of intersection spectra can a semigroup have? | [PDF](Preprint/JointSpectra.pdf) · [TeX](Preprint/JointSpectra.tex) |
| How many sets are needed to realize an intersection spectrum? | [PDF](Preprint/IndexCardinals.pdf) · [TeX](Preprint/IndexCardinals.tex) |
| All product intersection spectra from one finite symmetric generating set | [PDF](Preprint/NoncommutingCore.pdf) · [TeX](Preprint/NoncommutingCore.tex) |

## Reproducibility

The [formalization](Nathanson/sumsets/) contains 138 Lean modules. The [toolchain](Nathanson/lean-toolchain) pins Lean 4.37.1 and the [Lake configuration](Nathanson/lakefile.toml) pins mathlib. Each paper identifies the results covered by formal proofs.

To check the files and the recorded verification log, start in the repository root.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 Nathanson/verify_log.py
~~~

To rebuild the proofs and replay each module, use Lean 4.37.1, Lake, Git and Python 3.10 or later.

~~~sh
cd Nathanson
lake update
lake exe cache get $(python3 check.py sumsets --imports)
lake env python3 check.py sumsets --replay
~~~

The [finite computations](Nathanson/sumsets/spectra.py) and [independent tests](Nathanson/sumsets/check_spectra.py) are separate Python implementations. The manuscripts are preprints and have not undergone external peer review.
