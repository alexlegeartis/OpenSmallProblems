# Strong Rudin: exact verification through length 157

**Author:** Alexey Kravatskiy.

**Problem.** Does the progression $1,25,49,\ldots$ maximize the number of squares among all nonconstant integer arithmetic progressions of length $N\ge6$?

**Result.** Yes for every length $6\le N\le157$, without a restriction on the common difference. At length 157, a symmetric quartet forced by the length-155 bound rules out 22 square terms by rank-zero descent. The previous endpoint computation rules out 21 square terms at length 155. The reference has 20 squares at lengths 146–155 and 21 at length 156; monotonicity and one-term deletion fill the new interval. This verifies the optimum, not uniqueness. The general conjecture is open.

- **Eventual exact equality under Baker's strengthened \(abc\) and Dedekind-zeta GRH (8 December 2026).** The equality \(Q(N)=Q(N;24,1)\) holds for every sufficiently large \(N\), conditional on these inputs. Classical \(abc\) plus the same GRH instead gives the double-exponential obstruction \(\log q\ge\exp(c_\theta N^\theta)\) for every fixed \(\theta<1/24\) in large primitive counterexamples. [PDF](eventual-kummer.pdf) · [Proof](eventual-kummer.md) · [LaTeX](eventual-kummer.tex).
- **Large-step theorem (8 December 2026).** Any sufficiently long counterexample with $K$ squares needs $\log q\ge(1-o(1))K\log K$ and at least $K-O(1)$ distinct prime divisors of the step. [PDF](large-step.pdf) · [Source](large-step.tex).
- **Conditional bound from four equal differences (8 December 2026).** Classical \(abc\) gives \(\limsup Q(N)/\sqrt N\le\sqrt3\); a sufficiently large counterexample must also have every odd prime \(p\le N^{1/2-\delta}\) dividing its reduced step, for any fixed \(\delta>0\). [PDF](equal-differences.pdf) · [Source](equal-differences.tex).
- At 157: [quartet proof](solution.md#length-157-the-endpoints-force-one-symmetric-quartet) and [standalone integer check](verify/verify-157.py).
- Through 156: [PDF addendum](through156.pdf), [LaTeX source](through156.tex), [Markdown proof](solution.md), [new verifier and archived run logs](verify/README-155.md).
- Through 146: [original PDF](note.pdf), [LaTeX source](note.tex), [bibliography](references.bib), and [earlier verifier](verify/).
- [Historical checkpoints through 211 and 223](ARCHIVE.md) are reported results, not publicly replayed ranges.

The exact searches use the small-pattern classifications published by [González-Jiménez and Xarles (2014)](https://doi.org/10.1112/S1461157013000259). They do not rerun the original arithmetic geometry.
