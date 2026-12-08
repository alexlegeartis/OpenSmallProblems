# Lean formalization

The ordered and cyclic graph theorems use Mathlib alone. Vertices are
`Fin n` and edges are those of a `SimpleGraph`. The unique minimizer is
literally Mathlib's residue-class `turanGraph`, not merely an isomorphic graph.
Every graph theorem assumes exclusion of a clique of size `r + 1`; the cyclic
theorem also assumes `r ∣ n`. The linear and cyclic values include the exact
finite sums printed in the note, including the cyclic antipodal correction.

| Claim | Lean endpoints |
| --- | --- |
| Linear optimality and uniqueness | [`actual_linear_minimum`, `actual_linear_unique`](LinearGraph.lean) |
| Exact linear minimum | [`exact_linear_value`](LinearValue.lean) |
| Cyclic optimality and uniqueness | [`actual_cycle_minimum`](CyclicGraph.lean), [`actual_cycle_unique`](CyclicIsolation.lean) |
| Exact cyclic minimum | [`exact_cycle_value`](CyclicValue.lean) |
| From pair charges to blocker lower bounds | [`linear_blocker_bound`, `cycle_blocker_bound`](BlockerCharging.lean) |

The last row takes the per-blocker charge estimate as a hypothesis. Lean
checks the resulting summation and exact lower bounds, not the geometric
charge estimate for a convex arc or polygon.

## Replay

Use Lean 4.33.1 with Mathlib at commit
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
In that Mathlib checkout run `lake exe cache get`, then use
`bash verify.sh /absolute/path/to/mathlib` from this directory. The script
compiles all 12 modules into a fresh temporary directory. The eight endpoints
above depend only on `propext`, `Classical.choice`, and `Quot.sound`.
