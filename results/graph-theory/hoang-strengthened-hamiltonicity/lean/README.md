# Lean verification: Hoàng’s strengthened degree condition

Lean proves that the strengthened degree condition implies Hamiltonicity for every 3-tough graph and every 2-tough graph of odd order, and checks the corresponding implication for Hoàng’s original printed sum condition. The other cases are outside this result.

Vertices are `Fin n` with a symmetric irreflexive adjacency relation. Hamiltonicity is an actual cyclic ordering with adjacent successive vertices. Toughness counts distinct components after vertex deletion by choosing one surviving representative from each component. The ranked degrees, maximal non-Hamiltonian supergraph, degree closure, and final degree-sequence argument are proved for these graph definitions.

## External inputs

1. [Hoàng and Robin (2024), Lemmas 2.1–2.2](https://arxiv.org/abs/2303.03479): adding a nonedge with degree sum at least (n-1) for 2-tough graphs or (n-2) for 3-tough graphs preserves Hamiltonicity.
2. [Hoàng (1995), Theorem 3](https://doi.org/10.1016/0012-365X(93)E0214-O): the original (P(t)) degree condition suffices at (t=2,3).
3. [Bauer, Broersma, van den Heuvel and Veldman (1995), Corollary 12](https://doi.org/10.1016/0012-365X(93)E0204-H): a 3-tough graph with minimum degree (delta>n/4-1) is Hamiltonian.

The inputs are explicit theorem arguments in [HoangInputs.lean](HoangInputs.lean). The endpoints in [HoangMain.lean](HoangMain.lean) and [HoangOlder.lean](HoangOlder.lean) report only `propext`, `Classical.choice`, and `Quot.sound` as Lean axioms.

## Replay

Run `bash verify.sh /path/to/mathlib` from this directory, using Lean 4.33.1 and a built Mathlib checkout for that toolchain.
