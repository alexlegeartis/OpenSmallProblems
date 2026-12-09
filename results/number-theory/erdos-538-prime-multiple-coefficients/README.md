# Explicit Leading Bounds for Erdős's Prime-Multiple Problem

**Question.** How large can the reciprocal mass of a set of integers up to (N) be if no integer has more than (r) representations as a prime times a member of the set?

**Answer.** On the known scale (log N/loglog N), the leading lower coefficient is at least (1/[e(1+sqrt2)]) for cap two, (1/e) for cap three, and grows linearly with (r) for fixed (r). The leading upper coefficient is at most (r).

**Result.** Unconditional bounds for Erdős Problem #538. The optimal leading constant remains open. **Date:** 9 December 2026.

- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)
- [Independent finite-field check](check.py), run with `python3 check.py`. This checks the local coefficient counts and projective root cap in two small fields; the general argument is in the proof.
