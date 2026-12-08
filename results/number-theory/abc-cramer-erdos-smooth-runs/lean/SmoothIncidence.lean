import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace OSP.Erdos961

def smooth (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ k

def smoothRun (k n L : ℕ) : Prop := k < n ∧ ∀ i < L, smooth k (n+i)

def cutoffPrimes (k : ℕ) : Finset ℕ := (Finset.range (k+1)).filter Nat.Prime

noncomputable def theta (k : ℕ) : ℝ := ∑ p ∈ cutoffPrimes k, Real.log p

def hitIndices (n L p : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => p ∣ n+i)

theorem hit_count {n L p : ℕ} :
    (hitIndices n L p).card ≤ L/p+1 := by
  rw [← Finset.card_range (L/p+1)]
  refine Finset.card_le_card_of_injOn (s := hitIndices n L p) (t := Finset.range (L/p+1)) (fun i => i/p) ?_ ?_
  · intro i hi
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply Finset.mem_range.mpr
    change i/p < L/p+1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right h.le)
  · intro i hi j hj he
    have h₁ := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hi).2
    have h₂ := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hj).2
    have hmod : i % p = j % p := Nat.ModEq.add_left_cancel' n (h₁.trans h₂.symm)
    have hI := Nat.mod_add_div i p
    change i/p = j/p at he
    have hJ := Nat.mod_add_div j p
    rw [hmod, he] at hI
    omega

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem log_radical_eq (n : ℕ) :
    Real.log (radical n : ℝ) = ∑ p ∈ n.primeFactors, Real.log p := by
  rw [radical, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'

theorem prime_log_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem total_incidence {k n L : ℕ} (h : smoothRun k n L) :
    (∑ i ∈ Finset.range L, Real.log (radical (n+i) : ℝ)) =
    ∑ p ∈ cutoffPrimes k, ((hitIndices n L p).card : ℝ) * Real.log (p : ℝ) := by
  classical
  simp only [log_radical_eq]
  have parse (i : ℕ) (hi : i ∈ Finset.range L) :
      (n+i).primeFactors = (cutoffPrimes k).filter (fun p => p ∣ n+i) := by
    ext p
    have hn : n+i ≠ 0 := by have := h.1; omega
    simp only [Nat.mem_primeFactors_of_ne_zero hn, cutoffPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hp => ⟨⟨by have := h.2 i (Finset.mem_range.mp hi) p hp.1 hp.2; omega,hp.1⟩,hp.2⟩,
      fun hp => ⟨hp.1.2,hp.2⟩⟩
  calc
    _ = ∑ i ∈ Finset.range L, ∑ p ∈ cutoffPrimes k,
        if p ∣ n+i then Real.log p else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [parse i hi, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl


theorem log_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  calc
    _ = Real.log (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p)) := by
      exact congrArg Real.log (by exact_mod_cast Nat.prod_primeFactors_pow_factorization hn)
    _ = _ := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne')

theorem factorial_floor_le (L : ℕ) {p : ℕ} (hp : p.Prime) :
    L/p ≤ L.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (n := L) (b := Nat.log p L+2) (by omega)]
  have hm : 1 ∈ Finset.Ico 1 (Nat.log p L+2) := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  simpa using (Finset.single_le_sum (f := fun i : ℕ => L/p^i) (fun _ _ => Nat.zero_le _) hm)

theorem weighted_floor_le (k L : ℕ) :
    (∑ p ∈ cutoffPrimes k, (L/p : ℕ) * Real.log (p : ℝ)) ≤ Real.log (L.factorial : ℝ) := by
  rw [log_factorization L.factorial_ne_zero]
  let S := (cutoffPrimes k).filter (fun p => p ∈ L.factorial.primeFactors)
  have he : (∑ p ∈ cutoffPrimes k, (L/p : ℕ) * Real.log (p : ℝ)) =
      ∑ p ∈ S, (L/p : ℕ) * Real.log (p : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hS
    have hP : p.Prime := (Finset.mem_filter.mp hp).2
    have hnf : p ∉ L.factorial.primeFactors := fun hf => hS (Finset.mem_filter.mpr ⟨hp,hf⟩)
    have hlt : L < p := by
      by_contra hn
      exact hnf (hP.mem_primeFactors (Nat.dvd_factorial hP.pos (by omega)) L.factorial_ne_zero)
    simp [Nat.div_eq_of_lt hlt]
  rw [he]
  trans (∑ p ∈ S, (L.factorial.factorization p : ℝ) * Real.log (p : ℝ))
  · apply Finset.sum_le_sum
    intro p hp
    have hP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).2
    apply mul_le_mul_of_nonneg_right _ (prime_log_nonneg hP)
    exact_mod_cast factorial_floor_le L hP
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    · intro p hp _
      exact mul_nonneg (by positivity) (prime_log_nonneg (Nat.prime_of_mem_primeFactors hp))

theorem log_factorial_le {L : ℕ} (_h : 0 < L) :
    Real.log (L.factorial : ℝ) ≤ (L : ℝ) * Real.log (L : ℝ) := by
  have h₁ : 0 < (L.factorial : ℝ) := by exact_mod_cast L.factorial_pos
  have h₂ : (L.factorial : ℝ) ≤ (L : ℝ)^L := by exact_mod_cast Nat.factorial_le_pow L
  calc
    _ ≤ Real.log ((L : ℝ)^L) := Real.log_le_log h₁ h₂
    _ = _ := Real.log_pow _ _

theorem incidence_bound {k n L : ℕ} (h : smoothRun k n L) (hL : 0 < L) :
    (∑ i ∈ Finset.range L, Real.log (radical (n+i) : ℝ)) ≤
      theta k + (L : ℝ) * Real.log (L : ℝ) := by
  rw [total_incidence h]
  calc
    _ ≤ ∑ p ∈ cutoffPrimes k, (((L/p : ℕ) : ℝ)+1) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hP : p.Prime := (Finset.mem_filter.mp hp).2
      apply mul_le_mul_of_nonneg_right _ (prime_log_nonneg hP)
      exact_mod_cast (hit_count (n:=n) (L:=L) (p:=p))
    _ = theta k + ∑ p ∈ cutoffPrimes k, ((L/p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib, one_mul, theta]
      ac_rfl
    _ ≤ _ := add_le_add_right ((weighted_floor_le k L).trans (log_factorial_le hL)) _

#print axioms incidence_bound
end OSP.Erdos961
