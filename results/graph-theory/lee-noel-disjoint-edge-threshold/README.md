# The disjoint-edge threshold for many triangles

| Area | Problem | Result | Status |
|---|---|---|---|
| Combinatorics and graph theory | [Lee–Noel (2023/2026), Question 47](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p1/pdf/#page=25) | The threshold satisfies $\mathrm{DE}(kK_3)=\rho k+O(1)$, with $1.964<\rho<1.9653$. | Proof of convergence and a bounded remainder; the limit is characterized variationally and is computable. |

**Author:** Alexey Kravatskiy  
**Proof date:** 7 December 2026

- [Proof](solution.md)
- [Typeset note](note.pdf) and [LaTeX source](note.tex)
- [Lean formalization](lean/README.md)
- [Exact checker](verify.cjs): run `node verify.cjs` to verify the two numerical bounds.

## Result and scope

The threshold counts how many isolated edges make $k$ disjoint triangles uncommon in the two-color Ramsey multiplicity problem. The note proves the existence of the limiting ratio, an additive error bounded independently of $k$, and a certified numerical interval. It characterizes the limit by two simultaneous graphon inequalities without requiring an analytic formula for the optimal graphon.

The Lean proofs check the threshold, the interval and the arbitrary-precision certificates. They take the published commonness, graphon compactness, sampling and triangle-density results as explicit hypotheses.
