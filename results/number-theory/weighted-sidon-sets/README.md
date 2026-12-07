# Weighted Sidon sets: exact pressure, phase transitions, and typical spatial profile

| Area | Problem | Result | Status |
| --- | --- | --- | --- |
| Additive combinatorics | [Cameron–Erdős Sidon enumeration](https://doi.org/10.1515/9783110848632-008) ([Erdős Problem #861](https://www.erdosproblems.com/861)) | Exact leading weighted count at every positive activity, all transition points, and typical spatial profile away from the transitions | Unconditional extension of [Yang’s unweighted theorem](https://arxiv.org/html/2611.39808v1#S1.SS2) |

For a Sidon set $A\subseteq[n]$, assign weight $\lambda^{|A|}$. The logarithm of the total weight is
`(max_{a ≥ 1 integer} log(1 + aλ)/√a + o(1))√n`.
Adjacent optimal widths exchange at an infinite sequence of first-order transitions. At a transition the two cardinality scales both attain the leading exponential rate; limiting mixture weights are not determined. At every other activity the typical random set is spatially uniform at scale $\sqrt n$, simultaneously on all intervals. In particular a uniformly chosen Sidon subset has $(2/5+o(1))\sqrt n$ elements.

The unweighted enumeration in Erdős Problem #861 was already proved by Tianchi Yang (2026, Theorem 1.3). The present note develops the weighted and spatial extensions using Yang’s deferred-constraint containers and the Ruzsa–Saxton–Thomason modular construction.

**Alexey Kravatskiy · 6 December 2026**

- [Article (PDF)](note.pdf) · [LaTeX source](note.tex)
- [Written proof](solution.md) · [Bibliography](refs.bib)
- [Lean verification](lean/README.md): the finite weighted-container upper bound and modular lower construction, with their hypotheses and scope.
