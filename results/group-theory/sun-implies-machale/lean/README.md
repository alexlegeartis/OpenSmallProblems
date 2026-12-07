# Lean verification: Sun implies MacHale

[SunMacHaleFull.lean](SunMacHaleFull.lean) checks the whole [reduction](../solution.md). The endpoint `OSP.SunMacHale.sun_implies_machale` takes [Sun’s Conjecture 3.4(i)](https://arxiv.org/pdf/0803.3737v7#page=11) and constructs, for every odd integer `t > 3`, a finite nonabelian group of odd order with exactly `t` conjugacy classes.

The stronger endpoint `sun_implies_machale_affine` realizes each target with one affine group with prime cyclic translation subgroup and cyclic scalar complement. Lean constructs the quotient by conjugacy, derives the class-count formula, and verifies the exceptional arithmetic witness for 21. No group-theoretic realization or class-count theorem is assumed; the kernel reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1 and dependencies available:

```sh
lake env lean -j1 -M 3000 --stdin < /path/to/SunMacHaleFull.lean
```
