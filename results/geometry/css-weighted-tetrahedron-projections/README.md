# A non-coordinate extremal projection of a weighted tetrahedron

**Area:** Convex geometry and geometric probability  
**Problem:** [Codenotti–Santos–Schymura, Conjecture 5.3](https://doi.org/10.1007/s00454-021-00330-3). Do coordinate projections always attain the covering minima of a weighted standard terminal simplex?  
**Result:** No. At weights $(1,1,2,2)$, the second covering minimum is $5/6$, while the largest coordinate covering radius is $4/5$.  
**Status:** Unconditional refutation with an exact one-parameter family.  
**Proof date:** 8 December 2026

**Result:** Refutation of Codenotti–Santos–Schymura, Conjecture 5.3 (2019 preprint; published online 2021, journal issue 2022), with an exact covering-minimum formula. **Proof date:** 8 December 2026.

For the weighted tetrahedron \(S(1,1,t,t)\) with \(t\ge1\), the second covering minimum is \(1/2+1/(1+t)\). For \(t>1\), the best coordinate projection gives only \((t+2)/(2t+1)\). The proof supplies a non-coordinate quotient attaining the exact value and a matching bound for every rank-two quotient.

- [Proof](solution.md)
- [Article](note.pdf)
- [LaTeX source](note.tex)

## Lean replay

[Lean files and verification instructions](lean/README.md). Mathlib alone checks the affine-line counterexample and the exact rational-quotient maximum. The identification with the second covering minimum uses the [Kannan–Lovász characterization](https://doi.org/10.2307/1971436) as a named external input.
