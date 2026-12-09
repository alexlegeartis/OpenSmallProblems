import PaleySets
set_option linter.unusedSectionVars false
namespace OSP.Paley

theorem four_risk_margin {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (1/2:ℝ)*a^2 + 4*a^4 ≤ 2*a^2-a^3 := by
  have ha2 : a*a ≤ (1/2)*(1/2 : ℝ) := mul_le_mul ha' ha' ha (by norm_num)
  have h : 0 ≤ 2-a-4*a^2-1/2 := by nlinarith
  nlinarith only [mul_nonneg h (sq_nonneg a)]

theorem three_risk_margin {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (1/8:ℝ)*a^2 + (3*a^3-a^5) ≤ 2*a^2-a^3 := by
  have he : (1/2:ℝ)^3-a^3 ≤ (3/4)*(1/2-a) := by
    have ha2 : a^2 ≤ (1/4:ℝ) := by nlinarith [mul_le_mul ha' ha' ha (show 0 ≤ (1/2:ℝ) by norm_num)]
    have hh : 0 ≤ 3/4 - (a^2+a/2+1/4) := by linarith
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr ha')]
  have h : 0 ≤ 2-4*a+a^3-1/8 := by norm_num at he ⊢; linarith
  nlinarith only [mul_nonneg h (sq_nonneg a)]

theorem power_times_nat_antitone {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m:ℝ)*a^m ≤ (k:ℝ)*a^k := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ, pow_succ, show ((m:ℝ)+1)*(a^m*a) = (((m:ℝ)+1)*a)*a^m by ring]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast hk.trans hm
    calc
      _ ≤ ((m:ℝ)+1)*(1/2) := mul_le_mul_of_nonneg_left ha' (by positivity)
      _ ≤ _ := by linarith

#print axioms four_risk_margin
#print axioms three_risk_margin
#print axioms power_times_nat_antitone
end OSP.Paley

open scoped Pointwise BigOperators
namespace OSP.Paley
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The nonresidue character estimate excludes two large summands. -/
theorem paley_excludes {S A B : Finset G} {χ : G → ℝ} {cut : ℕ} {q : ℝ}
    (hχ : ∀ x ∈ S, χ x = -1) (hAB : A+B ⊆ S) (hq : q < 1)
    (hA : 0 < A.card) (hB : 0 < B.card)
    (paley : cut < A.card → cut < B.card →
       |∑ a ∈ A, ∑ b ∈ B, χ (a+b)| ≤ q*((A.card:ℝ)*(B.card:ℝ))) :
    min A.card B.card ≤ cut := by
  by_contra! h
  have hm₁ : cut < A.card := h.trans_le (min_le_left _ _)
  have hm₂ : cut < B.card := h.trans_le (min_le_right _ _)
  have he : (∑ a ∈ A, ∑ b ∈ B, χ (a+b)) = -(A.card:ℝ)*(B.card:ℝ) := by
    calc
      _ = ∑ a ∈ A, ∑ b ∈ B, (-1:ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hχ _ (hAB (Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩))
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hh := paley hm₁ hm₂
  have hd : 0 < (A.card:ℝ)*(B.card:ℝ) := by
    exact mul_pos (by exact_mod_cast hA) (by exact_mod_cast hB)
  rw [he, neg_mul, abs_neg, abs_of_pos hd] at hh
  exact (not_le_of_gt (by
    simpa using mul_lt_mul_of_pos_right hq hd)) hh

#print axioms paley_excludes
end OSP.Paley
