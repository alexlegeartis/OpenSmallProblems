import GreenBlocker
namespace OSP.Green69
open Finset
open scoped BigOperators

theorem dyadic_partial_sum (n : ℕ) :
    (∑ j ∈ range n, (1/2 : ℝ)^j)+2*(1/2 : ℝ)^n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith

theorem dyadic_tail_charge (J : Finset ℕ) (d : ℕ) (hd : 0<d)
    (hJ : ∀ j ∈ J, d < 2^j) :
    (∑ j ∈ J, (1/2 : ℝ)^j) ≤ 2/(d:ℝ) := by
  classical
  rcases J.eq_empty_or_nonempty with h|h
  · rw [h]; simp; positivity
  let a := J.min' h
  let b := J.max' h + 1
  have ha : a ∈ J := min'_mem _ _
  have sub : J ⊆ Ico a b := by
    intro j hj
    exact mem_Ico.mpr ⟨min'_le _ _ hj,Nat.lt_succ_of_le (le_max' _ _ hj)⟩
  have hadd (j : ℕ) :
      (1/2 : ℝ)^(a+j)=(1/2 : ℝ)^a*(1/2 : ℝ)^j := pow_add _ _ _
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have haR : (d:ℝ)<(2:ℝ)^a := by exact_mod_cast hJ a ha
  calc
    _ ≤ ∑ j ∈ Ico a b, (1/2 : ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by positivity)
    _ = (1/2 : ℝ)^a * ∑ j ∈ range (b-a), (1/2 : ℝ)^j := by
      rw [sum_Ico_eq_sum_range, mul_sum]
      apply sum_congr rfl
      intro j _
      exact hadd j
    _ ≤ (1/2 : ℝ)^a*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [dyadic_partial_sum (b-a),show (0:ℝ)≤2*(1/2 : ℝ)^(b-a) by positivity]
    _ ≤ _ := by
      rw [one_div, inv_pow, ← one_div, mul_comm, mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hdR haR.le

/-- Weight over levels ≤ twice the harmonic charge. `qualifies` can select
exactly the pairs in a common dyadic block at a given level. -/
theorem dyadic_double_count (s : Finset (ℕ×ℕ)) (levels : Finset ℕ)
    (qualifies : ℕ → (ℕ×ℕ) → Prop) [∀ j, DecidablePred (qualifies j)]
    (hp : ∀ p ∈ s, p.1<p.2)
    (hL : ∀ j ∈ levels, ∀ p ∈ s, qualifies j p → p.2-p.1 < 2^j)
    (B Q : ℝ)
    (hpoint : (∑ p ∈ s, (1:ℝ)/(p.2-p.1 : ℕ)) ≤ B)
    (hlower : ∀ j ∈ levels,
      Q ≤ ∑ p ∈ s, if qualifies j p then (1/2:ℝ)^j else 0) :
    (levels.card : ℝ)*Q ≤ 2*B := by
  classical
  calc
    _ = ∑ _j ∈ levels, Q := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ levels, ∑ p ∈ s, if qualifies j p then (1/2:ℝ)^j else 0 :=
      sum_le_sum hlower
    _ = ∑ p ∈ s, ∑ j ∈ levels, if qualifies j p then (1/2:ℝ)^j else 0 :=
      sum_comm
    _ ≤ ∑ p ∈ s, 2/((p.2-p.1 : ℕ):ℝ) := by
      apply sum_le_sum
      intro p hs
      rw [← sum_filter]
      exact dyadic_tail_charge _ _ (Nat.sub_pos_of_lt (hp p hs)) (fun j hj =>
        hL j (mem_filter.mp hj).1 p hs (mem_filter.mp hj).2)
    _ = 2*(∑ p ∈ s, (1:ℝ)/(p.2-p.1 : ℕ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoint (by norm_num)

#print axioms dyadic_tail_charge
#print axioms dyadic_double_count
end OSP.Green69
