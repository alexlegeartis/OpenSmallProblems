# Common-neighbor counts in projective norm graphs

| Area | Problem | Result | Status |
|---|---|---|---|
| Combinatorics and graph theory | [Bayer, Mészáros, Rónyai and Szabó (2026), Section 4, Conjectures 2, 3 and 4(i)](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/subgraphs-of-the-projective-norm-graph/0E40F7783A6A1E41E4D7285DCEDB6DDB) | For fixed $t\ge4$ and $s\le(t-1)!$, the number of labelled $K_{t,s}$ embeddings is $q^{t^2}+O_t(q^{t^2-1/2})$. Common-neighbor counts for fewer than $t$ vertices concentrate. | Proof; all prime powers. |

**Author:** Alexey Kravatskiy  
**Proof date:** 7 December 2026

- [Proof](solution.md)
- [Typeset note](note.pdf) and [LaTeX source](note.tex)

## Result and scope

In dimension parameter $t=4$, the result gives $q^{16}/(4!6!)+O(q^{31/2})$ unlabelled copies of $K_{4,6}$. The counting proof uses geometric monodromy, the Lang–Weil estimate and the Alon–Rónyai–Szabó common-neighbor bound. The separate clique conjecture and the Zarankiewicz problem are not settled here.

To build the PDF, run pdfLaTeX twice on `note.tex`.
