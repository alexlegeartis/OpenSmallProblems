import BarkerPolar
import Mathlib.Topology.Order.IntermediateValue

namespace OSP.Barker

noncomputable def phase (r : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := x + Real.arctan (w x / r)

theorem phase_injective {K : Set ℂ} (hc : Convex ℝ K) (h0 : (0 : ℂ) ∈ interior K)
    {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ}
    (hsgn : (∀ x, 0 < w x) ∨ (∀ x, w x < 0))
    (hK : ∀ x, onTangent r x (w x) ∈ K)
    (hI : ∀ x, onTangent r x (w x) ∉ interior K) : Function.Injective (phase r w) := by
  intro x y hxy
  have hx := tangent_polar hr x (w x)
  have hy := tangent_polar hr y (w y)
  change _ = _ * direction (phase r w x) at hx
  change _ = _ * direction (phase r w y) at hy
  rw [hxy] at hx
  simp only [← Complex.real_smul] at hx hy
  have hs : r/Real.cos (Real.arctan (w x/r)) = r/Real.cos (Real.arctan (w y/r)) :=
    boundary_equal_on_same_ray hc h0 (tangent_polar_radius_pos hr _) (tangent_polar_radius_pos hr _)
      (hx ▸ hK x) (hy ▸ hK y) (hx ▸ hI x) (hy ▸ hI y)
  have he : onTangent r x (w x) = onTangent r y (w y) := by rw [hx,hy,hs]
  have hn : w x ^ 2 = w y ^ 2 := by
    have hh := congrArg (fun z : ℂ => ‖z‖ ^ 2) he
    change ‖onTangent r x (w x)‖ ^ 2 = ‖onTangent r y (w y)‖ ^ 2 at hh
    rw [tangent_norm_sq,tangent_norm_sq] at hh
    linarith
  have hw : w x = w y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with hh | hh
    · exact hh
    · rcases hsgn with hp | hp
      · linarith [hp x,hp y]
      · linarith [hp x,hp y]
  unfold phase at hxy
  rw [hw] at hxy
  linarith

theorem phase_surjective {r : ℝ} {w : ℝ → ℝ} (hw : Continuous w) :
    Function.Surjective (phase r w) := by
  intro y
  have hc : Continuous (phase r w) := continuous_id.add (Real.continuous_arctan.comp (hw.div_const _))
  let a := y - Real.pi
  let b := y + Real.pi
  have hab : a ≤ b := by dsimp [a,b]; linarith [Real.pi_pos]
  suffices hy : y ∈ phase r w '' Set.Icc a b by
    obtain ⟨z,_,hz⟩ := hy
    exact ⟨z,hz⟩
  apply intermediate_value_Icc hab hc.continuousOn
  constructor
  · have h := Real.arctan_lt_pi_div_two (w a/r)
    unfold phase
    dsimp [a] at *
    linarith [Real.pi_pos]
  · have h := Real.neg_pi_div_two_lt_arctan (w b/r)
    unfold phase
    dsimp [b] at *
    linarith [Real.pi_pos]

theorem phase_strictMono {r : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hi : Function.Injective (phase r w)) : StrictMono (phase r w) := by
  have hc : Continuous (phase r w) := continuous_id.add (Real.continuous_arctan.comp (hw.div_const _))
  rcases hc.strictMono_of_inj hi with h | h
  · exact h
  · exfalso
    have hh := h (show (0:ℝ) < 2*Real.pi by positivity)
    unfold phase at hh
    linarith [Real.neg_pi_div_two_lt_arctan (w (2*Real.pi)/r),
      Real.arctan_lt_pi_div_two (w 0/r),Real.pi_pos]

noncomputable def phaseIso {r : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hi : Function.Injective (phase r w)) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (phase_strictMono hw hi) (phase_surjective hw)

@[simp] theorem phaseIso_apply {r : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hi : Function.Injective (phase r w)) (x : ℝ) :
    phaseIso hw hi x = phase r w x := rfl

#print axioms OSP.Barker.phaseIso
end OSP.Barker
