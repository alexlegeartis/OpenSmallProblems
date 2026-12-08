import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

open Set Function
namespace OSP.Barker

structure LiftPair where
  F : ℝ ≃o ℝ
  G : ℝ ≃o ℝ
  T : ℝ
  T_pos : 0 < T
  F_add : ∀ x, F (x + T) = F x + T
  G_add : ∀ x, G (x + T) = G x + T
  F_disp : ∀ x, x < F x ∧ F x < x + T/2
  G_disp : ∀ x, x < G x ∧ G x < x + T/2
  sign : ∀ x, F x < G x ↔ F.symm x < G.symm x
  sign_rev : ∀ x, G x < F x ↔ G.symm x < F.symm x

namespace LiftPair
variable (P : LiftPair)

def IsGap (a b : ℝ) : Prop :=
  a < b ∧ P.F a = P.G a ∧ P.F b = P.G b ∧ ∀ x ∈ Ioo a b, P.F x ≠ P.G x

theorem eq_iff_inv (x : ℝ) : P.F x = P.G x ↔ P.F.symm x = P.G.symm x := by
  simp only [le_antisymm_iff, ← not_lt, P.sign x, P.sign_rev x]

theorem eq_at_F {x : ℝ} (h : P.F x = P.G x) : P.F (P.F x) = P.G (P.F x) := by
  rw [P.eq_iff_inv, P.F.symm_apply_apply, h, P.G.symm_apply_apply]

theorem inv_ne {x : ℝ} (h : P.F x ≠ P.G x) : P.F.symm x ≠ P.G.symm x :=
  fun h' => h ((P.eq_iff_inv x).mpr h')

theorem gap_transport {a b : ℝ} (h : P.IsGap a b) : P.IsGap (P.F a) (P.F b) := by
  refine ⟨P.F.strictMono h.1,P.eq_at_F h.2.1,P.eq_at_F h.2.2.1,?_⟩
  intro y hy he
  have hxa : a < P.F.symm y := by
    apply P.F.lt_iff_lt.mp
    simpa using hy.1
  have hxb : P.F.symm y < b := by
    apply P.F.lt_iff_lt.mp
    simpa using hy.2
  have he' := (P.eq_iff_inv y).mp he
  have hF : P.F (P.F.symm y) = y := P.F.apply_symm_apply y
  have hG : P.G (P.F.symm y) = y := by rw [he', P.G.apply_symm_apply]
  exact h.2.2.2 _ ⟨hxa,hxb⟩ (hF.trans hG.symm)

theorem gap_unique_right {a b c : ℝ} (h : P.IsGap a b) (h' : P.IsGap a c) : b = c := by
  rcases lt_trichotomy b c with hh|hh|hh
  · exact False.elim (h'.2.2.2 b ⟨h.1,hh⟩ h.2.2.1)
  · exact hh
  · exact False.elim (h.2.2.2 c ⟨h'.1,hh⟩ h'.2.2.1)

theorem gap_ordered {a b c d : ℝ} (h : P.IsGap a b) (h' : P.IsGap c d)
    (hAC : a < c) : b ≤ c := by
  by_contra! hlt
  exact h.2.2.2 c ⟨hAC,hlt⟩ h'.2.1

theorem continuous_F : Continuous P.F := P.F.continuous
theorem continuous_G : Continuous P.G := P.G.continuous

theorem gap_flip {a b x y : ℝ} (h : P.IsGap a b) (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo (P.F a) (P.F b)) :
    P.F x < P.G x ↔ P.G y < P.F y := by
  have monoSign {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
      (hh : P.F u < P.G u) : P.F v < P.G v := by
    by_contra! hv'
    let f : ℝ → ℝ := fun x => P.F x - P.G x
    have hf : Continuous f := P.continuous_F.sub P.continuous_G
    by_cases huv : u ≤ v
    · obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc huv hf.continuousOn
        (show 0 ∈ Icc (f u) (f v) from ⟨sub_nonpos.mpr hh.le,sub_nonneg.mpr hv'⟩)
      exact h.2.2.2 w ⟨hu.1.trans_le hw.1,hw.2.trans_lt hv.2⟩ (sub_eq_zero.mp hzero)
    · obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc' (le_of_not_ge huv) hf.continuousOn
        (show 0 ∈ Icc (f u) (f v) from ⟨sub_nonpos.mpr hh.le,sub_nonneg.mpr hv'⟩)
      exact h.2.2.2 w ⟨hv.1.trans_le hw.1,hw.2.trans_lt hu.2⟩ (sub_eq_zero.mp hzero)
  have huv : P.F.symm y ∈ Ioo a b := by
    constructor
    · exact P.F.lt_iff_lt.mp (by simpa using hy.1)
    · exact P.F.lt_iff_lt.mp (by simpa using hy.2)
  have haux : P.F (P.F.symm y) < P.G (P.F.symm y) ↔ P.G y < P.F y := by
    rw [P.F.apply_symm_apply, P.sign_rev]
    have h := P.G.lt_iff_lt (x := P.G.symm y) (y := P.F.symm y)
    rw [P.G.apply_symm_apply] at h
    exact h
  exact ⟨fun hlt => haux.mp (monoSign hx huv hlt),fun hlt => monoSign huv hx (haux.mpr hlt)⟩

theorem coincidence_nonempty : ∃ x, P.F x = P.G x := by
  by_contra! hn
  let f : ℝ → ℝ := fun z => P.F z - P.G z
  have hf : Continuous f := P.continuous_F.sub P.continuous_G
  have step (u v : ℝ) (hu : f u < 0) (hv : 0 < f v) : False := by
    by_cases huv : u ≤ v
    · obtain ⟨w,_,hw⟩ := intermediate_value_Icc huv hf.continuousOn
        (show 0 ∈ Icc (f u) (f v) from ⟨hu.le,hv.le⟩)
      exact hn w (sub_eq_zero.mp hw)
    · obtain ⟨w,_,hw⟩ := intermediate_value_Icc' (le_of_not_ge huv) hf.continuousOn
        (show 0 ∈ Icc (f u) (f v) from ⟨hu.le,hv.le⟩)
      exact hn w (sub_eq_zero.mp hw)
  rcases lt_or_gt_of_ne (hn 0) with h|h
  · apply step 0 (P.F 0) (sub_neg.mpr h)
    apply sub_pos.mpr
    apply (P.sign_rev _).mpr
    rw [P.F.symm_apply_apply, ← P.G.lt_iff_lt, P.G.apply_symm_apply]
    exact h
  · apply step (P.G 0) 0 _ (sub_pos.mpr h)
    apply sub_neg.mpr
    apply (P.sign _).mpr
    rw [P.G.symm_apply_apply, ← P.F.lt_iff_lt, P.F.apply_symm_apply]
    exact h

theorem translate_F (x : ℝ) (k : ℤ) : P.F (x + k * P.T) = P.F x + k * P.T := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih
    push_cast
    rw [add_mul, one_mul, ← add_assoc, P.F_add, ih, add_assoc]
  | pred k ih =>
    push_cast at ih
    push_cast
    have h := P.F_add (x + (-(k:ℝ) - 1) * P.T)
    rw [show x + (-(k:ℝ) - 1) * P.T + P.T = x + (-(k:ℝ)) * P.T by ring, ih] at h
    linarith

theorem translate_G (x : ℝ) (k : ℤ) : P.G (x + k * P.T) = P.G x + k * P.T := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih
    push_cast
    rw [add_mul, one_mul, ← add_assoc, P.G_add, ih, add_assoc]
  | pred k ih =>
    push_cast at ih
    push_cast
    have h := P.G_add (x + (-(k:ℝ) - 1) * P.T)
    rw [show x + (-(k:ℝ) - 1) * P.T + P.T = x + (-(k:ℝ)) * P.T by ring, ih] at h
    linarith

theorem gap_translate (k : ℤ) {a b : ℝ} (h : P.IsGap a b) :
    P.IsGap (a+k*P.T) (b+k*P.T) := by
  refine ⟨add_lt_add_left h.1 _,?_,?_,?_⟩
  · rw [P.translate_F, P.translate_G, h.2.1]
  · rw [P.translate_F, P.translate_G, h.2.2.1]
  · intro x hx he
    let z := x-k*P.T
    have hz : z ∈ Ioo a b := ⟨by dsimp [z]; linarith [hx.1],by dsimp [z]; linarith [hx.2]⟩
    rw [show x=z+k*P.T by dsimp [z]; ring,P.translate_F,P.translate_G] at he
    exact h.2.2.2 z hz (add_right_cancel he)

end LiftPair
end OSP.Barker
