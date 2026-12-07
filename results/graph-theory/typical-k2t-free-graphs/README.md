# The edge distribution of typical \(K_{2,t}\)-free graphs

| Area | Problem | Result | Status |
| --- | --- | --- | --- |
| Extremal graph theory and asymptotic enumeration | How many edges does a uniform labelled \(K_{2,t}\)-free graph typically have, and how are they distributed? [Balogh–Samotij, 2010, §1](https://www.math.tau.ac.il/~samotij/papers/C4-free-dist-corrected.pdf#page=2) discusses half-extremal concentration. | For each fixed \(t\ge2\), the typical edge count is half the extremal count. Edges have the corresponding density simultaneously across all macroscopic vertex sets and cuts, with exponential concentration. | Unconditional. Weighted extension of [Yang (October 2026)](https://arxiv.org/abs/2610.39595v1) and [Yang (November 2026)](https://arxiv.org/abs/2611.39808v1); the note also gives weighted and fixed-edge enumeration. Ordinary forbidden subgraphs, not induced subgraphs. |

**Author:** Alexey Kravatskiy  
**Proof completed:** 6 December 2026

- [Proof (Markdown)](solution.md)
- [PDF](note.pdf) and [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [Lean checks: marked-pair encoding and simultaneous cuts](lean/README.md)

For a uniform graph on \(n\) labelled vertices forbidding \(K_{2,t}\), let
\(p_n=\sqrt{t-1}/(2\sqrt n)\). For all disjoint \(A,B\), simultaneously, the
number of \(A\)--\(B\) edges is \(p_n|A||B|+o(n^{3/2})\) with high probability.
The corresponding internal estimate holds for every \(A\). Taking all
vertices gives \(e(G)=(\sqrt{t-1}/4+o(1))n^{3/2}\).

The question of half-extremal concentration is stronger than the separately
numbered Balogh–Bollobás–Simonovits conjecture asking for fixed positive
separation from zero and the extremal count.
