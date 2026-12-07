# The non-induced oriented Erdős–Hajnal dichotomy

**Area:** Graph theory and Ramsey theory  
**Problem:** [Harutyunyan–McDiarmid conjecture, non-induced formulation (documented 2025, Conjecture 3)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p27/pdf#page=4)  
**Result:** All oriented graphs that avoid an ordinary copy of \(H\) have polynomial-size acyclic sets and a sublinear-power dichromatic bound **if and only if \(H\) is acyclic**. A cyclic \(H\) is excluded by counterexamples of any prescribed sufficiently large directed girth.  
**Status:** Complete classification for ordinary, not necessarily induced, subdigraph exclusion. A direct consequence of [Hajebi's amplification theorem (3 December 2026)](https://arxiv.org/abs/2612.06264v1); his cyclic-triangle disproof and classification of the induced version are prior. This does not settle classical two-color Erdős–Hajnal.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib)

## Lean replay

[Replay instructions and exact statements](lean/README.md). Lean checks Theorem 1 for a single forbidden graph and finite families, with real exponents and arbitrary real polynomials, and Proposition 2 for all sufficiently large orders. The cyclic direction takes [Hajebi’s Theorem 1.1](https://arxiv.org/html/2612.06264v1#S1.SS1) as a named input. The acyclic direction has no external theorem inputs.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
