import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace OSP.Fuglede
open Polynomial
open scoped BigOperators

theorem coeff_geom_digit {K : Type*} [Field K] (p h s d : ℕ)
    (Q : K[X]) (hQ : Q.natDegree < h) (hs : s < h) (hd : d < p) :
    ((∑ i ∈ Finset.range p, X ^ (i*h)) * Q).coeff (s+d*h) = Q.coeff s := by
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single d]
  · exact coeff_X_pow_mul Q (d*h) s
  · intro i _ hi
    rw [coeff_X_pow_mul']
    rcases Nat.lt_or_gt_of_ne hi with hil | hig
    · have hmul : (i+1)*h ≤ d*h := Nat.mul_le_mul_right _ (by omega)
      have hlo : i*h ≤ s+d*h := by rw [Nat.add_mul,one_mul] at hmul; omega
      rw [if_pos hlo]
      apply coeff_eq_zero_of_natDegree_lt
      rw [Nat.add_mul,one_mul] at hmul
      omega
    · have hmul : (d+1)*h ≤ i*h := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,one_mul] at hmul
      rw [if_neg (by omega)]
  · simp [hd]

theorem cyclotomic_divisible_short_digits {K : Type*} [Field K]
    (p n : ℕ) (hp : p.Prime) (P : K[X]) (hP : P.natDegree < p^(n+1))
    (hdvd : cyclotomic (p^(n+1)) K ∣ P) (s d e : ℕ)
    (hs : s < p^n) (hd : d < p) (he : e < p) :
    P.coeff (s+d*p^n) = P.coeff (s+e*p^n) := by
  by_cases hz : P = 0
  · simp [hz]
  obtain ⟨Q,hQ⟩ := hdvd
  have hzQ : Q ≠ 0 := by intro h; apply hz; simp [hQ,h]
  have hC : (cyclotomic (p^(n+1)) K).Monic := cyclotomic.monic _ _
  have hD : (cyclotomic (p^(n+1)) K).natDegree = p^n*(p-1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
  have hlt : Q.natDegree < p^n := by
    rw [hQ,natDegree_mul hC.ne_zero hzQ,hD,pow_succ] at hP
    have hh : p^n*(p-1) + p^n = p^n*p := by
      have heq : (p-1).succ = p := by omega
      rw [← Nat.mul_succ, heq]
    omega
  rw [hQ,cyclotomic_prime_pow_eq_geom_sum hp]
  simp_rw [← pow_mul, mul_comm (p^n)]
  rw [coeff_geom_digit p (p^n) s d Q hlt hs hd,
    coeff_geom_digit p (p^n) s e Q hlt hs he]

theorem prime_power_degree_gap {K : Type*} [Field K] (p n k : ℕ)
    (hp : p.Prime) (hk : n+1 < k) :
    p^(n+1) ≤ (cyclotomic (p^k) K).natDegree := by
  rw [natDegree_cyclotomic,Nat.totient_prime_pow hp (by omega)]
  have h1 : p^(n+1) ≤ p^(k-1) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have h2 : 1 ≤ p-1 := by have := hp.one_lt; omega
  exact h1.trans (by simpa using Nat.mul_le_mul_left (p^(k-1)) h2)

theorem cyclotomic_divisible_digits {K : Type*} [Field K] (p n k : ℕ)
    (hp : p.Prime) (hk : n+1 ≤ k) (P : K[X]) (hP : P.natDegree < p^(n+1))
    (hdvd : cyclotomic (p^k) K ∣ P) (s d e : ℕ)
    (hs : s < p^n) (hd : d < p) (he : e < p) :
    P.coeff (s+d*p^n) = P.coeff (s+e*p^n) := by
  rcases lt_or_eq_of_le hk with hlt | heq
  · have hz : P = 0 := by
      by_contra hn
      have h1 := Polynomial.natDegree_le_of_dvd hdvd hn
      have h2 := prime_power_degree_gap (K := K) p n k hp hlt
      omega
    simp [hz]
  · subst k
    exact cyclotomic_divisible_short_digits p n hp P hP hdvd s d e hs hd he

#print axioms cyclotomic_divisible_digits
end OSP.Fuglede

