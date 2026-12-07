# Exponential growth of binary Ulam words

| | |
|---|---|
| **Area** | Combinatorics on words |
| **Problem** | Eventual exponential growth of the count of binary Ulam words, asked by [Adutwum et al. (2025), p. 2](https://math.colgate.edu/~integers/z102/z102.pdf#page=2). |
| **Result** | For every n ≥ 95, u(n) ≥ ρ^(n−103), where ρ ≈ 1.1002762355 is the root > 1 of ρ^(−4) + ρ^(−12) = 1. |
| **Status** | Unconditional proof of eventual exponential growth; the density conjecture and exact growth rate remain open here. |
| **Author** | Alexey Kravatskiy |

[PDF note](note.pdf) · [TeX source](note.tex) · [Complete Markdown proof](solution.md) · [Certificate checker](verify.py)

From this directory, run `python3 verify.py` (standard library only). The checker verifies the explicit finite certificate directly using the original Ulam recursion; the proof explains why this finite certificate controls every length n ≥ 95.

Build the typeset note with `latexmk -pdf note.tex`; the numbered references are included in the TeX source.

[Lean verification](lean/README.md) checks the whole theorem from the recursive definition of binary Ulam words, with the exact real base and no external mathematical hypotheses.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
