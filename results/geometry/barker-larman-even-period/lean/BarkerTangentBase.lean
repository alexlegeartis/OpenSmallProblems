import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

namespace OSP.Barker

noncomputable def direction (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
noncomputable def onTangent (r x t : ℝ) : ℂ :=
  direction x * ((r : ℂ) + (t : ℂ) * Complex.I)

theorem direction_norm (x : ℝ) : ‖direction x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem direction_ne_zero (x : ℝ) : direction x ≠ 0 := by
  intro h
  simpa [h] using direction_norm x

theorem direction_add (x y : ℝ) : direction (x+y) = direction x * direction y := by
  unfold direction
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

theorem direction_neg (x : ℝ) : direction (-x) = (direction x)⁻¹ := by
  unfold direction
  rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem direction_periodic (x : ℝ) : direction (x+2*Real.pi) = direction x := by
  rw [direction_add]
  have h : direction (2*Real.pi) = 1 := by
    unfold direction
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  rw [h,mul_one]

theorem tangent_norm_sq (r x t : ℝ) : ‖onTangent r x t‖ ^ 2 = r^2+t^2 := by
  rw [onTangent,Complex.norm_mul,direction_norm,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem tangent_at_zero_inside {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (h : Metric.closedBall (0 : ℂ) r ⊆ interior K) (x : ℝ) :
    onTangent r x 0 ∈ interior K := by
  apply h
  rw [Metric.mem_closedBall,dist_zero_right]
  simp [onTangent,Complex.norm_mul,direction_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

end OSP.Barker
