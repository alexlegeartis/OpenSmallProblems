import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
open scoped Interval
open Complex

namespace OSP.MarcusBeta

theorem beta_int (k l : ℕ) :
    (∫ x : ℝ in 0..1, x^k * (1-x)^l) =
    ((k.factorial : ℝ) * (l.factorial : ℝ)) / ((k+l+1).factorial : ℝ) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast]
  rw [show (∫ x : ℝ in 0..1, (x:ℂ)^k*(1-(x:ℂ))^l) =
      Complex.betaIntegral ((k:ℂ)+1) ((l:ℂ)+1) by
    simp [Complex.betaIntegral,Complex.cpow_natCast] ]
  have ha : 0 < ((k:ℂ)+1).re := by simp; positivity
  have hb : 0 < ((l:ℂ)+1).re := by simp; positivity
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (k : ℂ) + 1 + ((l : ℂ) + 1) = ((k+l+1 : ℕ) : ℂ)+1 by
      push_cast; ring, Complex.Gamma_nat_eq_factorial]

theorem beta_weighted (n : ℕ) (c : ℕ → ℝ) :
    (∫ x : ℝ in 0..1, ∑ k ∈ Finset.range (n+1), (x^k * (1-x)^(n-k)) * c k) =
    (∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ) * ((n-k).factorial : ℝ)) * c k) /
      ((n+1).factorial : ℝ) := by
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_mul_const, beta_int]
    have K : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel' K]
    ring
  · intro k hk
    apply Continuous.intervalIntegrable
    fun_prop

#print axioms beta_int
#print axioms beta_weighted
end OSP.MarcusBeta
