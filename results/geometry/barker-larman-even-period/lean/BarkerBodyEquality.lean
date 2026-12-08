import BarkerProfile
import BarkerPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set Function
namespace OSP.Barker

theorem radial_membership_of_boundary {K : Set ℂ} (hc : Convex ℝ K)
    (h0 : (0:ℂ) ∈ interior K) (u : ℂ) {R : ℝ} (hR : 0<R)
    (hmem : R • u ∈ K) (hnot : R • u ∉ interior K)
    {s : ℝ} (hs : 0≤s) :
    s • u ∈ K ↔ s≤R := by
  constructor
  · intro hm
    by_contra! hl
    have hsp : 0<s := hR.trans hl
    have hh := hc.combo_interior_self_mem_interior h0 hm
      (sub_pos.mpr ((div_lt_one hsp).mpr hl)) (div_nonneg hR.le hsp.le)
      (by ring : (1-R/s)+R/s=1)
    rw [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hsp.ne'] at hh
    exact hnot hh
  · intro hl
    rcases hl.eq_or_lt with h|h
    · simpa only [h] using hmem
    · have hh := hc.combo_interior_self_mem_interior h0 hmem
        (sub_pos.mpr ((div_lt_one hR).mpr h)) (div_nonneg hs hR.le)
        (by ring : (1-s/R)+s/R=1)
      rw [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hR.ne'] at hh
      exact interior_subset hh

theorem equal_body_of_positive_arms {K L : Set ℂ} {r : ℝ} (hr : 0<r)
    (P : TangentProfile K r) (Q : TangentProfile L r)
    (hK : Convex ℝ K) (hL : Convex ℝ L)
    (h0K : (0:ℂ) ∈ interior K) (h0L : (0:ℂ) ∈ interior L)
    (hEq : P.a = Q.a) : K=L := by
  ext z
  obtain ⟨x,hx⟩ := phase_surjective (r:=r) P.a_cont (Complex.arg z)
  have hp := tangent_polar hr x (P.a x)
  let R := r/Real.cos (Real.arctan (P.a x/r))
  have hRp : 0<R := tangent_polar_radius_pos hr _
  let u := direction (Complex.arg z)
  have he : onTangent r x (P.a x) = R • u := by
    change onTangent r x (P.a x) = R • direction (Complex.arg z)
    rw [← hx,Complex.real_smul]
    exact hp
  have hzm : ‖z‖ • u = z := by
    rw [Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hLeft := radial_membership_of_boundary hK h0K u hRp
    (he ▸ P.a_mem x) (he ▸ P.a_boundary x) (norm_nonneg z)
  have he' : onTangent r x (Q.a x) = R • u := by simpa only [← hEq] using he
  have hRight := radial_membership_of_boundary hL h0L u hRp
    (he' ▸ Q.a_mem x) (he' ▸ Q.a_boundary x) (norm_nonneg z)
  rw [hzm] at hLeft hRight
  exact hLeft.trans hRight.symm

#print axioms equal_body_of_positive_arms
end OSP.Barker
