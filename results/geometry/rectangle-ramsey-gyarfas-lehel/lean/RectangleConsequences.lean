import RectangleMain
import RectangleDual
import RectangleSuprema
namespace OSP.Rectangle
open OSP.RectRamsey Finset

def REKPublishedRounding : Prop :=
  ∀ (g : ℝ), 1 ≤ g → ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Rect), Function.Injective F →
    (∀ (S : Finset ι), S.Nonempty →
      fractionalPiercing (fun i : S => F i) ≤ g * (alpha (fun i : S => F i):ℝ)) →
    (tau F:ℝ) ≤ roundFactor g * fractionalPiercing F

def REKPublishedFractionalEstimate : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Rect), Function.Injective F →
    fractionalPiercing F ≤ A * (alpha F:ℝ) * loglogShift (alpha F)

theorem rek_rounding_adapter (hLP : FiniteIncidenceLPDuality) (hREK : REKPublishedRounding) :
    REKRounding := by
  intro g hg ι f n F hF hsub
  rw [actual_fractional_packing_piercing_dual hLP]
  apply @hREK g hg ι f n F hF
  intro S hS
  rw [← actual_fractional_packing_piercing_dual hLP]
  exact hsub S hS

theorem rek_fractional_adapter (hLP : FiniteIncidenceLPDuality)
    (hREK : REKPublishedFractionalEstimate) : REKFractionalEstimate := by
  obtain ⟨A,hA,h⟩ := hREK
  exact ⟨A,hA,fun {ι} f n F hF => by
    rw [actual_fractional_packing_piercing_dual hLP]; exact @h ι f n F hF⟩

theorem rectangle_main (hLP : FiniteIncidenceLPDuality)
    (hREK : REKPublishedRounding) : (∃ B > 0, PiercingBound B) ↔ ∃ c > 0, RamseyAt c :=
  gyarfas_lehel_iff_rectangle_ramsey (rek_rounding_adapter hLP hREK)

theorem rectangle_quantitative (hLP : FiniteIncidenceLPDuality)
    (hREK : REKPublishedFractionalEstimate) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Rect), Function.Injective F →
      Real.sqrt ((Fintype.card ι:ℝ)/(A * loglogShift (Fintype.card ι))) ≤
        max (alpha F:ℝ) (omega F:ℝ) :=
  quantitative_rectangle_ramsey (rek_fractional_adapter hLP hREK)

def ColoringAt (C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F →
    ∃ (k : ℕ) (col : ι → Fin k), (k:ℝ) ≤ C * (omega F:ℝ) ∧
    ∀ i j, i ≠ j → col i = col j → ¬ Meets (F i) (F j)

theorem coloring_card_bound {ι : Type} [Fintype ι] (F : ι → Rect) {k : ℕ}
    (col : ι → Fin k) (hcol : ∀ i j, i ≠ j → col i = col j → ¬ Meets (F i) (F j)) :
    Fintype.card ι ≤ k * alpha F := by
  classical
  rw [← card_univ,card_eq_sum_card_fiberwise (f := col) (t := univ) (by simp [Set.MapsTo])]
  calc
    _ ≤ ∑ _ : Fin k, alpha F := by
      apply sum_le_sum
      intro j _
      apply card_le_familyMax (Independent F)
      intro i hi p hp hne
      exact hcol i p hne ((mem_filter.mp hi).2.trans (mem_filter.mp hp).2.symm)
    _ = _ := by simp

theorem coloring_product {C : ℝ} (H : ColoringAt C) : ProductBound C := by
  intro ι f n F hF
  obtain ⟨k,col,hk,hcol⟩ := @H ι f n F hF
  have hc : (Fintype.card ι:ℝ) ≤ (k:ℝ) * (alpha F:ℝ) := by
    exact_mod_cast coloring_card_bound F col hcol
  exact hc.trans (by
    simpa only [mul_assoc,mul_comm (omega F:ℝ)] using
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (alpha F)))

theorem coloring_piercing (hLP : FiniteIncidenceLPDuality) (hREK : REKPublishedRounding)
    {C : ℝ} (hC : 1 ≤ C) (H : ColoringAt C) :
      PiercingBound (C * roundFactor C) := by
  intro ι f n F hF
  have hb : FractionalBound C := product_to_fractional (zero_le_one.trans hC) (coloring_product H)
  exact @rounding_from_fractional (rek_rounding_adapter hLP hREK) _ hC hb ι f n F hF

theorem linear_piercing_weak_net {B : ℝ} (hB : 0 ≤ B) (h : PiercingBound B) :
    PiercingWithConstant B := by
  apply piercing_linear_weak_net_input hB
  apply piercing_bound_of_injective _ hB
  intro ι f F hF
  by_cases hex : Nonempty ι
  · exact @h ι f hex F hF
  · have he : IsEmpty ι := not_nonempty_iff.mp hex
    have hp : Pierces F ∅ := fun i => (he.false i).elim
    have ht : tau F = 0 := Nat.eq_zero_of_le_zero (tau_le_card hp)
    rw [ht,Nat.cast_zero]
    positivity

#print axioms rectangle_main
#print axioms rectangle_quantitative
#print axioms coloring_piercing
#print axioms linear_piercing_weak_net
end OSP.Rectangle
