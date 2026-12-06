# Near-quadratic lower bounds for the (15,12) and (16,13) problems

| Area | Problem | Result | Status |
| --- | --- | --- | --- |
| Extremal combinatorics | [Erdős–Frankl–Rödl Problem 6.2 (1986), lower-bound direction at $r=3$ and $e=12,13$](https://www.renyi.hu/~p_erdos/1986-17.pdf#page=8) | $\min\{f_3(n,15,12),f_3(n,16,13)\}\ge n^2\exp(-C(\log n)^{2/3})$ for all sufficiently large $n$ | Unconditional, with exact finite certificates. Not the separate Brown–Erdős–Sós upper bound, and not the all-$e$ conjecture. |

For every sufficiently large $n$ there is one linear tripartite $3$-uniform hypergraph on $n$ vertices with near-quadratically many edges in which every twelve distinct edges span at least sixteen vertices and every thirteen span at least seventeen. The same hypergraph satisfies the analogous exclusion for $3\le e\le 11$, as already proved for the construction of [Kong, Shangguan and Wang (2026), Remark 1.2 and Appendix A](https://arxiv.org/html/2611.05261v2). The new steps rule out twelve- and thirteen-edge configurations by convex mean relations and cubic factorization.

**Alexey Kravatskiy · 6 December 2026**

- [Article (PDF)](note.pdf) · [LaTeX source](note.tex)
- [Written proof](solution.md) · [Bibliography](refs.bib)
- Exact checkers for [$e=12$](verify-12.js) and [$e=13$](verify-13.js). Run `node verify-12.js` and `node verify-13.js`. Neither requires additional packages.
- [Lean verification](lean/README.md): the centered cubic reduction in section 1, with its hypotheses and scope.
