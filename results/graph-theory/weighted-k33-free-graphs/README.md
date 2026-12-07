# A weighted counting transition for $K_{3,3}$-free graphs

| Area | Problem | Result | Status |
| --- | --- | --- | --- |
| Extremal graph theory | Weighted enumeration of [ordinary $K_{3,3}$-free graphs](https://arxiv.org/html/2611.39808v1#S1.SS1) | Exact pressure for every fixed activity $\lambda\ge2/5$, an exact first-order transition, and sharp dilute pressure and fixed-size entropy | Unconditional in the stated regimes; exact pressure throughout $0<\lambda<2/5$ not determined |

Give each labelled $K_{3,3}$-free graph $G$ on $[n]$ weight $\lambda^{e(G)}$, and sum these weights to obtain $Z_n(\lambda)$. For every fixed $\lambda\ge2/5$,

$$
\lim_{n\to\infty}\frac{\log Z_n(\lambda)}{n^{5/3}}
=\frac12\max\!\left\{\log(1+\lambda),\,2^{-5/3}\log(1+4\lambda+2\lambda^2)\right\}.
$$

The branches cross at $\lambda_c\approx0.409489392$. Above the crossing the extremal-host count gives the correct exponent; below it, a two-fold matching lift strictly beats that count. At coexistence both cardinality scales have full exponential rate, but their limiting probabilities are not determined.

In the dilute regime, **first** take $n\to\infty$ at fixed positive activity or edge density and **then** let that parameter approach zero. With $x=e(G)/n^{5/3}$, the sharp pressure constant is $0.2903065926\ldots$ at scale $\lambda^{2/3}n^{5/3}$, and the fixed-size log count is $(1.5x\log(1/x)-0.96342421\ldots\,x+o(x))n^{5/3}$ in that successive-limit sense. The note gives exact expressions and extends the dilute theorem to every fixed $K_{2,t}$ and other cases with a sharp Füredi leading constant.

The ordinary unweighted count was already determined by [Yang, 29 November 2026](https://arxiv.org/abs/2611.39808v1). [Balogh–Samotij (2011), Theorem 4](https://www.math.tau.ac.il/~samotij/papers/Kmm-free-full.pdf#page=3) gave earlier fixed-edge upper bounds.

**Alexey Kravatskiy · 6 December 2026**

- [Article (PDF)](note.pdf) · [LaTeX source](note.tex)
- [Written proof](solution.md) · [Bibliography](refs.bib)
- [Finite-case certificate](verify.py): run `python3 verify.py`. It uses only Python's standard library and integer arithmetic.
- [Lean check: finite matching branch](lean/README.md)
