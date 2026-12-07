# Lean verification: the rhombus escape threshold

The endpoint is [`OSP.BellmanRhombus.bellman_real_threshold`](BellmanRhombusReal.lean). For every long diagonal length **D > 0** and smaller angle **0 < α ≤ 90°**, Lean checks both claims of the note:

1. The infimum of lengths of continuous rectifiable curves that cannot be placed inside the rhombus equals **D** if and only if **α ≥ 60°**.
2. For **α < 60°**, there is such a curve of length below every **M > 3D sin(α/2)/(1 + sin(α/2))**. This is a strict improvement over **D**, not a formula for the acute-angle optimum.

The sole geometric input is `GerrietsPoole60`, an explicit theorem argument: every continuous rectifiable planar arc of length at most one fits by an orthogonal transformation and translation in the 60° rhombus of long diagonal one. [Poole and Gerriets (1973)](https://doi.org/10.1090/S0002-9904-1973-13215-X) prove the unit-length cover; the at-most-one statement follows by extending a shorter arc. The cover itself and that extension are taken together as the input, not formalized here. Lean checks the projection and zigzag argument, the passage to actual arcs via arclength reparametrization, and the change of scale to arbitrary D. The endpoint uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

Use Lean **4.33.1** and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with `lean` and `lake` on PATH:

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib4 && lake exe cache get Mathlib.Analysis.ConstantSpeed \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic \
  Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Tactic)
bash replay.sh ./mathlib4
```

Replay checked on 7 December 2026.
