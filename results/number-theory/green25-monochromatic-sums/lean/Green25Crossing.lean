import Green25Midpoint

open scoped BigOperators
namespace OSP.Green25
theorem card_surviving {ι : Type*} [DecidableEq ι] (D A B : Finset ι) :
    D.card ≤ (D \ (A ∪ B)).card + A.card + B.card := by
  have h₁ : (D ∩ (A ∪ B)).card ≤ (A ∪ B).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h₂ := Finset.card_union_le A B
  have h₃ := Finset.card_sdiff_add_card_inter D (A ∪ B)
  omega
theorem block_midpoint_drop_after_exceptions {ι : Type*} [DecidableEq ι]
    (I D A B : Finset ι) (hDI : D ⊆ I) (x y : ι → ℝ) {δ m : ℝ}
    (hδ : 0 ≤ δ)
    (hD : 19 * δ * m ≤ (D.card : ℝ))
    (hA : (A.card : ℝ) ≤ 8 * δ * m) (hB : (B.card : ℝ) ≤ 8 * δ * m)
    (hx : ∀ i ∉ A, δ ≤ |x i|) (hy : ∀ i ∉ B, δ ≤ |y i|)
    (hsgn : ∀ i ∈ D, (x i ≤ 0 ∧ 0 ≤ y i) ∨ (y i ≤ 0 ∧ 0 ≤ x i)) :
    (∑ i ∈ I, |(x i + y i) / 2|) ≤
      ((∑ i ∈ I, |x i|) + (∑ i ∈ I, |y i|)) / 2 - 3 * δ^2 * m := by
  let C := D \ (A ∪ B)
  have hCI : C ⊆ I := Finset.sdiff_subset.trans hDI
  have hcountNat := card_surviving D A B
  have hcount : (D.card : ℝ) ≤ (C.card : ℝ) + A.card + B.card := by
    dsimp [C]
    exact_mod_cast hcountNat
  have hC : 3 * δ * m ≤ (C.card : ℝ) := by linarith only [hcount,hD,hA,hB]
  have hcross : ∀ i ∈ C, (x i ≤ -δ ∧ δ ≤ y i) ∨ (y i ≤ -δ ∧ δ ≤ x i) := by
    intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    have xa := hx i (fun h => hi'.2 (Finset.mem_union_left _ h))
    have yb := hy i (fun h => hi'.2 (Finset.mem_union_right _ h))
    rcases hsgn i hi'.1 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [abs_of_nonpos h₁] at xa
      rw [abs_of_nonneg h₂] at yb
      exact Or.inl ⟨by linarith only [xa], yb⟩
    · rw [abs_of_nonpos h₁] at yb
      rw [abs_of_nonneg h₂] at xa
      exact Or.inr ⟨by linarith only [yb], xa⟩
  have ht := block_midpoint_bound I C hCI x y hδ hcross
  calc
    _ ≤ _ - (C.card : ℝ) * δ := ht
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_right hC hδ
      nlinarith only [hmul]
#print axioms block_midpoint_drop_after_exceptions
end OSP.Green25
