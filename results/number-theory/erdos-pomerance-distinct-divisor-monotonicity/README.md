# Strict monotonicity for distinct-divisor matchings

| Area | Problem | Result | Status | Proof date |
|---|---|---|---|---|
| Number theory and combinatorics | [Erdős–Pomerance, §6 (1983)](https://math.dartmouth.edu/~carlp/PDF/38.pdf#page=19): is the limiting proportion of integers in \([n,cn]\) admitting distinct proper divisors strictly monotone? | Yes. The limiting matching count \(\delta(c)\) is concave, and \(\delta(c)/(c-1)\) is strictly decreasing. The inverse interval-length asymptotic follows for every target proportion in \((1/2,1)\). | Unconditional proof | 7 December 2026 |

- [Solution](solution.md)
- [PDF](note.pdf)
- [LaTeX source](note.tex)
- [Lean verification](lean/README.md)

The divisor assigned to \(m\) may be any nontrivial proper divisor \(1<d<m\). This is distinct from Grimm's conjecture, which requires the divisors to be prime. The 1995 theorem of [Balasubramanian and Soundararajan](https://doi.org/10.37236/1216) answers a different question, about the absolute deficit \(c/2-\delta(c)\).
