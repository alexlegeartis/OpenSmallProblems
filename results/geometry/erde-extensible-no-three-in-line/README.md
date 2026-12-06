# A deterministic polynomial-time construction for the extensible no-three-in-line problem

| | |
|---|---|
| **Area** | Discrete geometry and algorithms |
| **Problem** | Explicit construction in [Erde's extensible no-three-in-line question](https://arxiv.org/html/2310.18163v1#S5), 2023, Conjecture 5.1 and its following paragraph. |
| **Result** | A deterministic polynomial-time algorithm outputs the restriction of one fixed no-three-collinear set to each square [n]². It has at least 2^(−23)n points for every sufficiently large n and can preserve a prescribed finite no-three-collinear prefix. |
| **Status** | Unconditional derandomization of [Korsky's 2026 probabilistic existence proof](https://hexagonmath.org/2611.00977v1). Does not solve the exact finite-grid saturation problem. |
| **Author** | Alexey Kravatskiy |

[PDF note](note.pdf) · [TeX source](note.tex) · [Complete Markdown proof](solution.md) · [References](refs.bib)

Build the typeset note with `latexmk -pdf note.tex`; the numbered references are included in the TeX source.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
