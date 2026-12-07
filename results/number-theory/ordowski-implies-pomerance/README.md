# Ordowski's least-prime conjecture implies Pomerance's prime-predecessor conjecture

**Area:** Number theory  
**Problem:** [Pomerance’s divisibility conjecture (1974), p. 298](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf#page=2).  
**Result:** The full conjecture follows if the least prime congruent to $1$ modulo $n$ is less than $n^2$ for every $n>1$, as proposed by [Ordowski (2016)](https://oeis.org/A034694/internal). The proof uses this bound at composite moduli as well.  
**Scope:** Conditional implication. [Barthel and Müller (2022), Proposition 11](https://doi.org/10.1080/00029890.2022.2116250) use a stronger input. The result does not settle Carmichael’s conjecture.  
**Proof date:** 7 December 2026

[PDF](note.pdf) · [Proof](solution.md) · [LaTeX](note.tex) · [Checker](verify.py)

Run `python3 verify.py` to verify all 50 residual cases and the integer cutoff comparisons.

[Lean verification](lean/README.md) checks the complete implication with Ordowski’s conjecture as its only mathematical premise.
