# Lean replay: Erdős #982 for strictly convex octagons

**Input.** Eight Euclidean points in strict cyclic convex order: the points are distinct and the oriented determinant of every cyclically ordered triple is positive. Reversing the listing handles clockwise order.

**Output.** `OSP.Octagon.erdos982_euclidean_octagon` gives a vertex and four other vertices whose distances from it are pairwise distinct. The separate `OSP.Octagon.regularOctagonExact` checks sharpness using explicit planar coordinates. This proves the eight-vertex case only.

**What Lean checks.** The proof constructs a minimum enclosing disk supported by two or three vertices, proves the cyclic cap and quadrilateral inequalities, and derives a contradiction from the finite distance-order constraints. `OctagonOrders.lean` contains explicit proofs over an arbitrary linear order, derived from a trimmed propositional certificate. Each clause is proved in Lean; neither an external SAT solver nor native evaluation runs during replay. There are no unproved external mathematical inputs. The final theorem and the sharpness check depend only on `propext`, `Classical.choice`, and `Quot.sound`; neither depends on `sorryAx` or a native-computation axiom.

## Reproduce

From this directory, with Elan:

```sh
lake update
lake exe cache get
lake build Mathlib.Analysis.Convex.Caratheodory
bash replay.sh
```

Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The replay builds one module at a time; the tested process used a 4400 MB Lean memory cap. It prints the axiom sets of the order proof, the main Euclidean theorem and the regular-octagon check. To regenerate, rather than replay, the static order proof, run `python3 generate-order-proof.py /path/to/cadical lean`. The earlier [native-certificate version](https://github.com/alexlegeartis/OpenSmallProblems/tree/0fe9a3f4d97e343e719b857ba43b68ba826f8505/results/geometry/erdos-982-convex-octagons/lean) is retained in Git history.
