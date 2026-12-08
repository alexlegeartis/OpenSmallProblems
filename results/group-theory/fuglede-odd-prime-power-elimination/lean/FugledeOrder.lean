import RelativeCyc
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

namespace OSP.Fuglede
open Polynomial

theorem gcd_block_scalar (p m : ℕ) (hp : p.Prime) (ho : 2 < p) (hm : ¬p ∣ m) :
    Int.gcd (p : ℤ) ((m : ℤ) * ((p : ℤ)-2)) = 1 := by
  have hpn : ¬p ∣ p-2 := by
    intro hd
    have hpos : 0 < p-2 := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  have hco : p.Coprime (m*(p-2)) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hm h
    · exact hpn h)
  rw [Int.gcd_eq_natAbs_gcd_natAbs]
  have hcast : ((p : ℤ)-2) = ((p-2 : ℕ) : ℤ) := by omega
  simpa [hcast, Int.natAbs_mul] using hco

theorem phase_root_large_order (p a n : ℕ) (hp : p.Prime) (θ : ℂ)
    (ha : θ^(p^a) = 1) (hneq : θ^(p^n) ≠ 1) :
    ∃ k, n+1 ≤ k ∧ k ≤ a ∧ IsPrimitiveRoot θ (p^k) := by
  have hd : orderOf θ ∣ p^a := orderOf_dvd_of_pow_eq_one ha
  obtain ⟨k,hka,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hθ : IsPrimitiveRoot θ (p^k) := by rw [← hk]; exact IsPrimitiveRoot.orderOf θ
  have hn : n+1 ≤ k := by
    by_contra h
    have hdiv : p^k ∣ p^n := pow_dvd_pow p (by omega)
    rcases hdiv with ⟨q,hq⟩
    apply hneq
    rw [hq,pow_mul,hθ.pow_eq_one,one_pow]
  exact ⟨k,hn,hka,hθ⟩

#print axioms phase_root_large_order
end OSP.Fuglede

