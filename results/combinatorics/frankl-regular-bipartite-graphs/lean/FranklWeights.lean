import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset
namespace OSP.Frankl

/-- The cardinality-to-probability estimate for distinct images. Pick one
    representative of sufficient mass for each output in the event. -/
theorem image_card_mul_le_mass
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (φ : A → B) (w : A → ℚ) (h0 : ∀ a, 0≤w a)
    (E : Finset B) (q : ℚ)
    (lift : ∀ z ∈ E, ∃ a, φ a=z ∧ q≤w a) :
    (E.card : ℚ)*q ≤ ∑ a ∈ univ.filter (fun a => φ a∈E), w a := by
  classical
  let F := E.attach
  have l (z : {z // z∈E}) : ∃ a, φ a=z.1 ∧ q≤w a := lift z.1 z.2
  choose a ah aw using l
  have hinj : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    exact (ah x).symm.trans ((congrArg φ h).trans (ah y))
  let V := F.image a
  have hv : V ⊆ univ.filter (fun a => φ a∈E) := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_univ _,(ah z).symm ▸ z.2⟩
  calc
    _ = ∑ _z ∈ F, q := by simp [F,sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ F, w (a z) := sum_le_sum fun z _ => aw z
    _ = ∑ z ∈ V, w z := (sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hv (fun a _ _ => h0 a)

theorem weighted_exception
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (φ : A → B) (w : A → ℚ) (h0 : ∀ a, 0≤w a)
    (T : Finset A) (U E : Finset B) {q : ℚ}
    (hT : T.Nonempty) (hq : 0<q) (hconst : ∀ a∈T, w a=q)
    (hinj : Set.InjOn φ (T : Set A)) (hU : T.image φ ⊆ U)
    (hlift : ∀ z∈U∩E, ∃ a, φ a=z ∧ q≤w a) :
    ((U∩E).card : ℚ)/U.card ≤
      (∑ a ∈ univ.filter (fun a => φ a∈E), w a) / (∑ a∈T, w a) := by
  classical
  have hTU : T.card≤U.card := by
    have hh := card_le_card hU
    rw [card_image_of_injOn hinj] at hh
    exact hh
  have hTa : (0:ℚ)<T.card := by exact_mod_cast card_pos.mpr hT
  have hUa : (0:ℚ)<U.card := by exact_mod_cast (card_pos.mpr hT).trans_le hTU
  have hW : (∑ a∈T,w a) = (T.card:ℚ)*q := by
    rw [sum_congr rfl hconst]
    simp [sum_const,nsmul_eq_mul]
  rw [hW]
  have hm := image_card_mul_le_mass φ w h0 (U∩E) q
    hlift
  have hs := sum_le_sum_of_subset_of_nonneg
    (show (univ.filter (fun a => φ a∈U∩E)) ⊆ univ.filter (fun a=>φ a∈E) from
      fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (mem_filter.mp ha).2).2⟩)
    (show ∀ a ∈ univ.filter (fun a => φ a∈E),
      a ∉ univ.filter (fun a=>φ a∈U∩E) → 0≤w a from fun a _ _ => h0 a)
  have hu : ((U∩E).card:ℚ)*q ≤ ∑ a ∈ univ.filter (fun a=>φ a∈E), w a := hm.trans hs
  have hQ : (0:ℚ)<(T.card:ℚ)*q := mul_pos hTa hq
  calc
    _ ≤ ((U∩E).card:ℚ)/T.card :=
      div_le_div_of_nonneg_left (by positivity : (0:ℚ)≤(U∩E).card) hTa (by exact_mod_cast hTU)
    _ = (((U∩E).card:ℚ)*q)/((T.card:ℚ)*q) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hu hQ.le

#print axioms weighted_exception
end OSP.Frankl
