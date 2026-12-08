import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace OSP.HarmonicTuran
attribute [local instance] Classical.propDecidable

variable {E I : Type*} [Fintype E] [Fintype I]

noncomputable def intervalCount (contains : I → E → Prop)
    (missing : E → Prop) (i : I) : ℝ := by
  classical
  exact ∑ e : E, if contains i e ∧ missing e then 1 else 0

noncomputable def energy (weight : E → ℝ) (missing : E → Prop) : ℝ := by
  classical
  exact ∑ e : E, if missing e then weight e else 0

theorem energy_eq (contains : I → E → Prop) (coef : I → ℝ) (missing : E → Prop) :
    energy (fun e => ∑ i : I, if contains i e then coef i else 0) missing =
      ∑ i : I, coef i * intervalCount contains missing i := by
  classical
  unfold energy intervalCount
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : missing e <;> simp [h, mul_ite]

theorem minimizes (contains : I → E → Prop) (coef : I → ℝ)
    (base cand : E → Prop) (coef_pos : ∀ i, 0 < coef i)
    (counts : ∀ i, intervalCount contains base i ≤ intervalCount contains cand i) :
    energy (fun e => ∑ i : I, if contains i e then coef i else 0) base ≤
    energy (fun e => ∑ i : I, if contains i e then coef i else 0) cand := by
  classical
  rw [energy_eq, energy_eq]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (counts i) (coef_pos i).le

theorem equal_counts (contains : I → E → Prop) (coef : I → ℝ)
    (base cand : E → Prop) (coef_pos : ∀ i, 0 < coef i)
    (counts : ∀ i, intervalCount contains base i ≤ intervalCount contains cand i)
    (heq : energy (fun e => ∑ i : I, if contains i e then coef i else 0) base =
      energy (fun e => ∑ i : I, if contains i e then coef i else 0) cand) :
    ∀ i, intervalCount contains base i = intervalCount contains cand i := by
  classical
  rw [energy_eq, energy_eq] at heq
  intro i
  by_contra hn
  have hh := mul_lt_mul_of_pos_left (lt_of_le_of_ne (counts i) hn) (coef_pos i)
  have hlt : (∑ j : I, coef j * intervalCount contains base j) <
      ∑ j : I, coef j * intervalCount contains cand j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (counts j) (coef_pos j).le)
      ⟨i, Finset.mem_univ _, hh⟩
  exact (ne_of_lt hlt) heq


noncomputable def linearCount (E : Finset (ℕ × ℕ)) (missing : ℕ × ℕ → Prop)
    (a b : ℕ) : ℝ :=
  ∑ e ∈ E, if (a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < b) ∧ missing e then 1 else 0

theorem recover (E : Finset (ℕ × ℕ)) (missing : ℕ × ℕ → Prop)
    {a b : ℕ} (hab : a < b) :
    linearCount E missing a (b+1) - linearCount E missing (a+1) (b+1) -
      linearCount E missing a b + linearCount E missing (a+1) b =
        if (a,b) ∈ E ∧ missing (a,b) then 1 else 0 := by
  classical
  unfold linearCount
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ e ∈ E, if e = (a,b) ∧ missing e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ _
      simp only [Prod.mk.injEq]
      by_cases hm : missing (i,j)
      · by_cases hi : a = i <;> by_cases hj : b = j
        · subst i; subst j; simp [hab]
        · by_cases h : j < b
          · have h' : j < b+1 := by omega
            simp [hi, Ne.symm hj, hm, h, h']
          · have h' : ¬ j < b+1 := by omega
            simp [hi, Ne.symm hj, hm, h, h']
        · by_cases h : a ≤ i
          · have h' : a+1 ≤ i := by omega
            simp [hj, Ne.symm hi, hm, h, h']
          · have h' : ¬ a+1 ≤ i := by omega
            simp [hj, Ne.symm hi, hm, h, h']
        · by_cases h : a ≤ i
          · have h' : a+1 ≤ i := by omega
            simp [Ne.symm hi, hm, h, h']
          · have h' : ¬ a+1 ≤ i := by omega
            simp [Ne.symm hi, hm, h, h']
      · simp [hm]
    _ = _ := by
      rw [show (fun e : ℕ × ℕ => if e = (a,b) ∧ missing e then (1 : ℝ) else 0) =
        (fun e => if e = (a,b) then (if missing (a,b) then 1 else 0) else 0) from by
          funext e; by_cases h : e = (a,b) <;> simp_all]
      rw [Finset.sum_ite_eq']
      by_cases h : (a,b) ∈ E <;> simp [h]

#print axioms energy_eq
#print axioms minimizes
#print axioms equal_counts
#print axioms recover
end OSP.HarmonicTuran
