import SmoothIncidence
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
namespace OSP.Erdos961

def ClassicalABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      Real.log (c : ℝ) ≤ (1+ε) * Real.log (radical (a*b*c) : ℝ) + K

theorem log_radical_nonneg (n : ℕ) : 0 ≤ Real.log (radical n : ℝ) := by
  rw [log_radical_eq]
  exact Finset.sum_nonneg fun _ hp => prime_log_nonneg (Nat.prime_of_mem_primeFactors hp)

theorem log_radical_adjacent {n : ℕ} (hn : 0 < n) :
    Real.log (radical (n*(n+1)) : ℝ) =
    Real.log (radical n : ℝ) + Real.log (radical (n+1) : ℝ) := by
  have hc : Nat.Coprime n (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  simp only [log_radical_eq, hc.primeFactors_mul]
  exact Finset.sum_union ((Nat.disjoint_primeFactors hn.ne' (Nat.succ_ne_zero n)).mpr hc)

theorem pair_sum (f : ℕ → ℝ) (r : ℕ) :
    (∑ i ∈ Finset.range r, (f (2*i)+f (2*i+1))) = ∑ i ∈ Finset.range (2*r), f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show 2*(r+1) = ((2*r)+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem adjacent_average {k n L : ℕ} {ε K : ℝ} (h : smoothRun k n L)
    (hL : 0 < L) (hε : 0 ≤ ε)
    (abc_adj : ∀ a : ℕ, 0 < a → Real.log ((a+1 : ℕ) : ℝ) ≤
      (1+ε) * Real.log (radical (a*(a+1)) : ℝ) + K) :
    (L/2 : ℕ) * Real.log (n : ℝ) ≤
      (1+ε) * (theta k + (L : ℝ)*Real.log (L : ℝ)) + (L/2 : ℕ)*K := by
  have hn : 0 < n := by have := h.1; omega
  let f : ℕ → ℝ := fun i => Real.log (radical (n+i) : ℝ)
  have he (i : ℕ) : Real.log (n : ℝ) ≤ (1+ε)*(f (2*i)+f (2*i+1))+K := by
    have H := abc_adj (n+2*i) (by omega)
    rw [log_radical_adjacent (by omega)] at H
    change Real.log ((n+2*i+1 : ℕ) : ℝ) ≤ _ at H
    refine (Real.log_le_log (by exact_mod_cast hn) (show (n : ℝ) ≤ ((n+2*i+1 : ℕ) : ℝ) by exact_mod_cast (show n ≤ n+2*i+1 by omega))).trans ?_
    simpa [f, Nat.add_assoc] using H
  have hs : (∑ i ∈ Finset.range (L/2), (f (2*i)+f (2*i+1))) ≤ ∑ i ∈ Finset.range L, f i := by
    rw [pair_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro i _ _
      exact log_radical_nonneg (n+i)
  calc
    _ = ∑ _ ∈ Finset.range (L/2), Real.log (n : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range (L/2), ((1+ε)*(f (2*i)+f (2*i+1))+K) := by
      exact Finset.sum_le_sum fun i _ => he i
    _ = (1+ε)*(∑ i ∈ Finset.range (L/2), (f (2*i)+f (2*i+1))) + (L/2 : ℕ)*K := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ ≤ _ := by gcongr; exact hs.trans (incidence_bound h hL)

theorem abc_adjacent (a : ℕ) {ε K : ℝ}
    (abc : ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
      Real.log (c : ℝ) ≤ (1+ε)*Real.log (radical (a*b*c) : ℝ)+K)
    (ha : 0 < a) :
    Real.log ((a+1 : ℕ) : ℝ) ≤ (1+ε)*Real.log (radical (a*(a+1)) : ℝ)+K := by
  simpa [add_comm 1 a] using abc 1 a (a+1) (by decide) ha (Nat.add_comm 1 a) (Nat.coprime_one_left a)

def consecutivePrime (a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a < b ∧ ∀ p : ℕ, p.Prime → a < p → b ≤ p

theorem bracket {n L : ℕ} (hn : 3 ≤ n) (_hL : 0 < L)
    (h : ∀ i < L, ¬ (n+i).Prime) :
    ∃ a b, consecutivePrime a b ∧ a < n ∧ n+L ≤ b := by
  classical
  let S := (Finset.range n).filter Nat.Prime
  have hs : S.Nonempty := ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩⟩
  let a := S.max' hs
  have ha := Finset.mem_filter.mp (Finset.max'_mem S hs)
  have hex : ∃ b : ℕ, a < b ∧ b.Prime := by
    obtain ⟨b,hb,hP⟩ := Nat.exists_infinite_primes (a+1)
    exact ⟨b,by omega,hP⟩
  let b := Nat.find hex
  have hb := Nat.find_spec hex
  have leB (p : ℕ) (hpa : a < p) (hP : p.Prime) : b ≤ p := Nat.find_min' hex ⟨hpa,hP⟩
  refine ⟨a,b,⟨ha.2,hb.2,hb.1,fun p hp hpa => leB p hpa hp⟩,Finset.mem_range.mp ha.1,?_⟩
  by_contra hb'
  have ha' : n ≤ b := by
    by_contra hb''
    have hin : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb.2⟩
    have hle : b ≤ a := Finset.le_max' S b hin
    omega
  have hp := h (b-n) (by omega)
  rw [Nat.add_sub_of_le ha'] at hp
  exact hp hb.2

#print axioms adjacent_average
#print axioms bracket
end OSP.Erdos961
