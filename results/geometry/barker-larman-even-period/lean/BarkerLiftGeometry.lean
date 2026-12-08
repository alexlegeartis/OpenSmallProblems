import BarkerProfile
import BarkerPhase
import BarkerDynamics

open Set
namespace OSP.Barker

theorem zero_inside {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Metric.closedBall (0:ℂ) r ⊆ interior K) : (0 : ℂ) ∈ interior K :=
  hd (Metric.mem_closedBall_self hr.le)

namespace TangentProfile
variable {K : Set ℂ} {r : ℝ} (P : TangentProfile K r)
variable (hr : 0 < r) (hc : Convex ℝ K) (h0 : (0 : ℂ) ∈ interior K)

noncomputable def plusIso : ℝ ≃o ℝ :=
  phaseIso P.a_cont (phase_injective hc h0 hr (Or.inl P.a_pos) P.a_mem P.a_boundary)

noncomputable def minusIso : ℝ ≃o ℝ :=
  phaseIso P.b_cont.neg (phase_injective hc h0 hr
    (Or.inr (fun x => neg_lt_zero.mpr (P.b_pos x))) P.b_mem P.b_boundary)

noncomputable def lift : ℝ ≃o ℝ := (P.plusIso hr hc h0).trans (P.minusIso hr hc h0).symm

theorem phase_lift_eq (x : ℝ) :
    phase r P.a x = phase r (fun t => -(P.b t)) (P.lift hr hc h0 x) := by
  change P.plusIso hr hc h0 x = P.minusIso hr hc h0 (P.lift hr hc h0 x)
  simp [lift]

theorem lift_periodic (x : ℝ) :
    P.lift hr hc h0 (x+2*Real.pi) = P.lift hr hc h0 x+2*Real.pi := by
  apply (P.minusIso hr hc h0).injective
  change phase r (fun t => -(P.b t)) (P.lift hr hc h0 (x+2*Real.pi)) =
    phase r (fun t => -(P.b t)) (P.lift hr hc h0 x+2*Real.pi)
  rw [← P.phase_lift_eq hr hc h0 (x+2*Real.pi)]
  unfold phase
  simp only [P.a_periodic,P.b_periodic]
  have h := P.phase_lift_eq hr hc h0 x
  unfold phase at h
  linarith

theorem lift_arm_eq (x : ℝ) : P.a x = P.b (P.lift hr hc h0 x) := by
  let y := P.lift hr hc h0 x
  have hx := tangent_polar hr x (P.a x)
  have hy := tangent_polar hr y (-(P.b y))
  change _ = _ * direction (phase r P.a x) at hx
  change _ = _ * direction (phase r (fun t => -(P.b t)) y) at hy
  rw [P.phase_lift_eq hr hc h0 x] at hx
  change _ = _ * direction (phase r (fun t => -(P.b t)) y) at hx
  simp only [← Complex.real_smul] at hx hy
  have hs : r/Real.cos (Real.arctan (P.a x/r)) = r/Real.cos (Real.arctan (-(P.b y)/r)) :=
    boundary_equal_on_same_ray hc h0 (tangent_polar_radius_pos hr _) (tangent_polar_radius_pos hr _)
      (hx ▸ P.a_mem x) (hy ▸ P.b_mem y) (hx ▸ P.a_boundary x) (hy ▸ P.b_boundary y)
  have he : onTangent r x (P.a x) = onTangent r y (-(P.b y)) := by rw [hx,hy,hs]
  have hn := congrArg (fun z : ℂ => ‖z‖^2) he
  change ‖onTangent r x (P.a x)‖ ^ 2 = ‖onTangent r y (-(P.b y))‖ ^ 2 at hn
  rw [tangent_norm_sq,tangent_norm_sq,neg_sq] at hn
  have hsq : P.a x^2 = P.b y^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith [P.a_pos x,P.b_pos y]

theorem lift_disp_eq (x : ℝ) :
    P.lift hr hc h0 x - x = 2 * Real.arctan (P.a x/r) := by
  have h := P.phase_lift_eq hr hc h0 x
  unfold phase at h
  rw [neg_div,Real.arctan_neg,← P.lift_arm_eq hr hc h0 x] at h
  linarith

theorem lift_disp (x : ℝ) :
    x < P.lift hr hc h0 x ∧ P.lift hr hc h0 x < x+Real.pi := by
  have h := P.lift_disp_eq hr hc h0 x
  have hpos := Real.arctan_pos.mpr (div_pos (P.a_pos x) hr)
  have hlt := Real.arctan_lt_pi_div_two (P.a x/r)
  constructor <;> linarith

theorem lift_arm_out (x : ℝ) :
    LiftPair.arm r (P.lift hr hc h0 x-x) = P.a x := by
  unfold LiftPair.arm
  rw [P.lift_disp_eq hr hc h0 x,show ∀ u : ℝ, 2*u/2=u by intro; ring,Real.tan_arctan]
  field_simp

theorem lift_arm_in (x : ℝ) :
    LiftPair.arm r ((P.lift hr hc h0).symm x-x) = -(P.b x) := by
  let X := P.lift hr hc h0
  have e := P.lift_arm_out hr hc h0 (X.symm x)
  have b := P.lift_arm_eq hr hc h0 (X.symm x)
  change LiftPair.arm r (X (X.symm x)-X.symm x) = _ at e
  change _ = P.b (X (X.symm x)) at b
  rw [X.apply_symm_apply] at e b
  unfold LiftPair.arm at e ⊢
  rw [show X.symm x-x = -(x-X.symm x) by ring,neg_div,Real.tan_neg,mul_neg]
  linarith

end TangentProfile
#print axioms TangentProfile.lift_arm_in
end OSP.Barker
