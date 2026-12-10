import MarcusPhase
import MarcusBeta
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators Interval
open OSP.MarcusMoments OSP.MarcusCoefficients OSP.MarcusPhase OSP.MarcusBeta

namespace OSP.MarcusSphereMoment
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem coeff_scale (a b : α → ℂ) (u v : ℂ) (k : ℕ) :
    coeff (fun i => a i*u) (fun i => b i*v) k =
      coeff a b k * (u^k * v^(Fintype.card α-k)) := by
  classical
  rw [coeff, coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have E := (Finset.mem_filter.mp hs).2
  simp only [switchedProd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl, E]
  ring

variable (a b : α → ℂ)

def phaseMoment (L : ℕ) (w : ℂ) (x : ℝ) : ℝ :=
  (∑ t ∈ Finset.range L, Complex.normSq (∏ i,
     (a i*(Real.sqrt x : ℂ)*w^t+b i*(Real.sqrt (1-x) : ℂ)))) / L

theorem phaseMoment_eq {L : ℕ} {w : ℂ} (h : IsPrimitiveRoot w L)
    (hL : Fintype.card α < L) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    phaseMoment a b L w x =
    ∑ k ∈ Finset.range (Fintype.card α+1),
      (x^k * (1-x)^(Fintype.card α-k)) * Complex.normSq (coeff a b k) := by
  have H := phase_product h hL (fun i => a i*(Real.sqrt x : ℂ))
    (fun i => b i*(Real.sqrt (1-x) : ℂ))
  apply Complex.ofReal_injective
  simp only [phaseMoment, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [H]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [mul_div_cancel_left₀ _ hL0]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_scale, Complex.normSq_mul, Complex.normSq_mul]
  simp only [map_pow, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hx.1,
    Real.sq_sqrt (sub_nonneg.mpr hx.2), Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem gram2_sphereMoment {L : ℕ} {w : ℂ} (h : IsPrimitiveRoot w L)
    (hL : Fintype.card α < L) :
    (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))) =
    (((Fintype.card α+1).factorial : ℕ) : ℂ) *
      ((∫ x : ℝ in 0..1, phaseMoment a b L w x) : ℂ) := by
  have H : (∫ x : ℝ in 0..1, phaseMoment a b L w x) =
      ∫ x : ℝ in 0..1, ∑ k ∈ Finset.range (Fintype.card α+1),
        (x^k*(1-x)^(Fintype.card α-k))*Complex.normSq (coeff a b k) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply phaseMoment_eq a b h hL
    simpa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx
  rw [intervalIntegral.integral_ofReal, H, beta_weighted, gram2_normsum]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero (Fintype.card α+1))]
  apply Finset.sum_congr rfl
  intro k hk
  simp [weight, nsmul_eq_mul]

theorem phaseMoment_shift {L : ℕ} {w z : ℂ} (h : IsPrimitiveRoot w L)
    (hL : Fintype.card α < L) (hz : ‖z‖ = 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    phaseMoment (fun i => a i*z) b L w x = phaseMoment a b L w x := by
  rw [phaseMoment_eq _ _ h hL hx, phaseMoment_eq _ _ h hL hx]
  apply Finset.sum_congr rfl
  intro k hk
  have H := coeff_scale a b z 1 k
  simp only [mul_one, one_pow] at H
  rw [H, Complex.normSq_mul, map_pow, Complex.normSq_eq_norm_sq z, hz]
  simp

#print axioms phaseMoment_shift
#print axioms gram2_sphereMoment
end
end OSP.MarcusSphereMoment
