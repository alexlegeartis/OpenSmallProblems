import BrocardCutoff
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorization.Basic
namespace OSP.Brocard

/-- Product of distinct prime divisors. Only positive arguments are used. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Coefficient-one square-exponent abc conjecture, with literal pairwise coprimality. -/
def ABCSquare : Prop :=
  ∀ a b c : ℕ, 0<a → 0<b → 0<c → a+b=c →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    c ≤ radical (a*b*c)^2

theorem radical_factorial_divisor_bound {b n : ℕ} (h : b ∣ n.factorial) :
    radical b ≤ primorial n := by
  unfold radical
  rw [primorial_eq_prod_primesLE]
  apply Nat.le_of_dvd (by rw [← primorial_eq_prod_primesLE]; exact primorial_pos _)
  apply Finset.prod_dvd_prod_of_subset _ _ _
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨hp'.dvd_factorial.mp ((Nat.dvd_of_mem_primeFactors hp).trans h),hp'⟩

theorem factorial_split {n m : ℕ} (hn : 2≤n) (h : n.factorial + 1 = m^2) :
    ∃ b : ℕ, 0<b ∧ m=2*b+1 ∧ n.factorial=4*b*(b+1) := by
  have heven : n.factorial % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide) hn)
  have hm : m^2%2 = 1 := by
    rw [← h, Nat.add_mod,heven]
  have hod : m%2=1 := by
    by_contra! hh
    have he : m%2=0 := by have := Nat.mod_lt m (by decide : 0<2); omega
    rw [Nat.pow_mod,he] at hm
    norm_num at hm
  let b := m/2
  have hb : m=2*b+1 := by
    have hs := Nat.mod_add_div m 2
    omega
  have hpos : 0<b := by
    by_contra! hz
    have hb0 : b=0 := by omega
    have hm1 : m=1 := by omega
    have hp := Nat.factorial_pos n
    rw [hm1] at h
    omega
  refine ⟨b,hpos,hb,?_⟩
  rw [hb] at h
  nlinarith only [h]

theorem brocard_cutoff (hABC : ABCSquare) {n m : ℕ} (h : n.factorial+1=m^2) : n<1024 := by
  by_contra! hn
  obtain ⟨b,hb,hm,hfactor⟩ := factorial_split (by omega) h
  have hc : Nat.Coprime b (b+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)
  have hbc : b*(b+1) ∣ n.factorial := ⟨4,by rw [hfactor]; ring⟩
  have hbnd := hABC 1 b (b+1) (by decide) hb (by omega) (Nat.add_comm _ _)
    (Nat.coprime_one_left _) (Nat.coprime_one_left _) hc
  rw [one_mul] at hbnd
  have hrad : radical (b*(b+1)) ≤ 4^n :=
    (radical_factorial_divisor_bound hbc).trans (primorial_le_four_pow n)
  have hbnd' : b+1 ≤ 16^n := by
    calc
      _ ≤ _ := hbnd
      _ ≤ (4^n)^2 := Nat.pow_le_pow_left hrad 2
      _ = _ := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hfinal : n.factorial ≤ 4*256^n := by
    calc
      _ = 4*(b*(b+1)) := by rw [hfactor,mul_assoc]
      _ ≤ 4*((b+1)^2) := by
        rw [pow_two]
        gcongr
        omega
      _ ≤ 4*(16^n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbnd' 2)
      _ = _ := by rw [← pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num
  exact (not_lt_of_ge hfinal) (cutoff hn)

#print axioms brocard_cutoff
end OSP.Brocard
