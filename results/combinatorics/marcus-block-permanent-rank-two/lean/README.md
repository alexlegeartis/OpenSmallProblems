# Lean verification: Marcus’s block-permanent inequality in rank two

The endpoint [`OSP.MarcusPSD.marcus_psd_rank_two`](MarcusPSD.lean) takes a complex Hermitian positive semidefinite matrix `A` of rank at most two, indexed by nonempty finite block and within-block types. It proves that the permanent of the matrix of block permanents is at most the permanent of `A`, and that both permanents are real. This is the full statement of [Theorem 1](../solution.md).

**External input.** [Tubbenhauer, Theorem 1A.1](https://arxiv.org/html/2611.22058v1) is supplied as an explicit hypothesis only for at most three blocks or four blocks of size two (size one is also covered directly). The Lean proof checks the rank-two Gram representation, the large-parameter bounds, and the five- and six-block comparisons for blocks of size two. It does not assume Marcus’s conjecture. The endpoint’s only kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`.

**Replay.** From this directory, with Lean via elan, Python 3 and Git:

```sh
lake update
lake exe cache get $(awk '/^import Mathlib/ { print $2 }' Marcus*.lean | sort -u)
lake env python3 verify.py
```

The verifier creates a fresh temporary build directory and finishes by checking the public endpoint. Lean 4.33.1 and Mathlib are pinned here.
