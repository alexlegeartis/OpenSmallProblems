# Robust domination and the Caccetta–Häggkvist threshold

| Area | Problem | Result | Status |
|---|---|---|---|
| Graph theory | [Caccetta–Häggkvist conjecture (1978)](https://arxiv.org/html/0908.2791v4#S1) | For every fixed `ℓ ≥ 3` and `s ≥ 1`, the minimum-outdegree density threshold at directed girth greater than `ℓ` is unchanged among outregular oriented graphs with linear vertex connectivity and linearly many common predecessors for every set of at most `s` vertices. | Proved reduction; the conjecture remains open. |

**Author:** Alexey Kravatskiy  
**Proof date:** 7 December 2026

- [Proof](solution.md)
- [Typeset note](note.pdf) and [LaTeX source](note.tex)
- [Lean verification](lean/README.md)

The proof uses the high-girth common-predecessor construction in [Anbalagan et al. (2015), Theorem 11](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.78). The new argument is a density-preserving combination with an arbitrary short-cycle-free seed. It is a mathematical construction, not a numerical or computer-assisted certificate.

To build the PDF, run `sh build.sh` with pdfLaTeX and the standard `lmodern`, `geometry`, AMS, and `hyperref` packages installed. The script runs pdfLaTeX three times to resolve cross-references and PDF bookmarks.
