# Borg’s cross-intersecting families: Lean formalization

[Conjectures 3.2 and 3.5 in Borg (2012)](https://doi.org/10.1016/j.jcta.2011.12.002) are proved in [BorgMain.lean](BorgMain.lean). Let `H` be a finite hereditary family containing a nonempty set, `N = H.card`, and `s = bestStar H` the largest star size. For every `k ≥ 2`, the admissible objects are `k` subfamilies of `H` such that every two distinct indexed subfamilies are cross-intersecting.

| Lean endpoint | Exact maximum |
| --- | --- |
| `OSP.Borg.borg_conjecture_3_2` | `max N (k * s)` for the sum of the sizes |
| `OSP.Borg.borg_conjecture_3_5` | `s ^ k` for the product of the sizes |

Both end in `IsGreatest`: Lean checks the upper bound and a family attaining it. The Walsh projection and the two-family odds inequality are proved in [BorgWalsh.lean](BorgWalsh.lean) and [BorgOdds.lean](BorgOdds.lean). No external theorem is assumed. Both endpoints print the standard axioms `[propext, choice, Quot.sound]`.

## Replay

Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib project with the imports built:

```sh
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for m in Walsh Odds Main; do
    lean -o "Borg$m.olean" "Borg$m.lean"
  done
' _ /absolute/path/to/this/lean/directory
```
