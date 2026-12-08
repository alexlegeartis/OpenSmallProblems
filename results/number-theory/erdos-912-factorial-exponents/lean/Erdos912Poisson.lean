import Erdos912Gaussian
import Mathlib.Analysis.SpecialFunctions.Exponential

open Filter Set MeasureTheory Finset
open scoped Topology BigOperators

namespace OSP.Erdos912
noncomputable section

def poissonTerm912 (j : ℕ) (x : ℝ) : ℝ := 2 * (-2*x^2)^j / (j+1).factorial

theorem poissonTerm912_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j => poissonTerm912 j x) (density912 x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-2*x^2)
  rw [← Real.exp_eq_exp_ℝ] at h
  have htail := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at htail
  have hd := (htail.mul_left (-1 / x^2))
  have hfun : (fun j => poissonTerm912 j x) =
      (fun j : ℕ => -1/x^2 * ((-2*x^2)^(j+1)/(j+1).factorial)) := by
    funext j
    unfold poissonTerm912
    rw [pow_succ]
    field_simp [hx.ne']; ring
  have hval : density912 x = -1/x^2*(Real.exp (-2*x^2)-1) := by
    unfold density912 gaussian912
    field_simp [hx.ne']; ring
  rw [hfun,hval]
  exact hd

theorem poissonTerm912_integral_hasSum (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    HasSum (fun j => ∫ s in a..b, poissonTerm912 j s) (∫ s in a..b, density912 s) := by
  let w : ℕ → ℝ := fun j => 2 * (2*b^2)^j / (j+1).factorial
  have hw : Summable w := by
    have h := NormedSpace.expSeries_div_hasSum_exp (2*b^2)
    have hs : Summable (fun j : ℕ => (2*b^2)^j/(j:ℕ).factorial) := h.summable
    have hh : Summable (fun j : ℕ => 2*((2*b^2)^j/(j:ℕ).factorial)) := hs.mul_left 2
    apply Summable.of_nonneg_of_le (g := w) (f := fun j : ℕ => 2*((2*b^2)^j/(j:ℕ).factorial)) _ _ hh
    · intro j
      dsimp [w]; positivity
    · intro j
      dsimp [w]
      rw [mul_div_assoc]
      gcongr
      omega
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (bound := fun j _ => w j)
  · intro j
    exact ((continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).pow j)).div_const _).aestronglyMeasurable
  · intro j
    apply Eventually.of_forall
    intro x hx
    have hh : x ∈ Ioc a b := by simpa [uIoc_of_le hab] using hx
    have hxp : 0 < x := ha.trans hh.1
    simp only [Real.norm_eq_abs, poissonTerm912, w, abs_div, abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_of_nonneg (show (0:ℝ) ≤ (↑((j+1).factorial):ℝ) by positivity), abs_of_nonpos (show (-2:ℝ)*x^2 ≤ 0 by nlinarith [sq_nonneg x])]
    have hpow : x^2 ≤ b^2 := by exact pow_le_pow_left₀ hxp.le hh.2 2
    rw [show -((-2:ℝ)*x^2) = 2*x^2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) j) (by norm_num)) (by positivity)
  · exact Eventually.of_forall (fun _ _ => hw)
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro x hx
    have hh : x ∈ Ioc a b := by simpa [uIoc_of_le hab] using hx
    exact poissonTerm912_hasSum (ha.trans hh.1)


theorem poissonTerm912_integral_closed (j : ℕ) (a b : ℝ) :
    (∫ s in a..b, poissonTerm912 j s) =
    (-1:ℝ)^j * (2:ℝ)^(j+1) *
      (b^(2*j+1) / ((2*j+1:ℕ)*(j+1).factorial) -
       a^(2*j+1) / ((2*j+1:ℕ)*(j+1).factorial)) := by
  have he (s : ℝ) : poissonTerm912 j s =
       (2*(-2:ℝ)^j / (j+1).factorial) * s^(2*j) := by
    unfold poissonTerm912
    rw [mul_pow, pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [show (-2:ℝ)^j = (-1:ℝ)^j * 2^j by rw [← mul_pow]; norm_num]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, show (2:ℝ)^(j+1) = 2^j*2 by rw [pow_succ]]
  field_simp

theorem bonferroni912_limit
    (mom : ℕ → ℕ → ℝ) (target : ℕ → ℝ) (limits : ℕ → ℝ) (L : ℝ)
    (hMom : ∀ j, Tendsto (mom j) atTop (𝓝 (limits j)))
    (hSeries : HasSum (fun j => (-1:ℝ)^j*limits j) L)
    (hBounds : ∀ m n,
      (∑ j ∈ range (2*m), (-1:ℝ)^j*mom j n) ≤ target n ∧
      target n ≤ (∑ j ∈ range (2*m+1), (-1:ℝ)^j*mom j n)) :
    Tendsto target atTop (𝓝 L) := by
  have htr (k : ℕ) :
      Tendsto (fun n => ∑ j ∈ range k, (-1:ℝ)^j*mom j n)
        atTop (𝓝 (∑ j ∈ range k, (-1:ℝ)^j*limits j)) := by
    exact tendsto_finsetSum _ fun j _ => (hMom j).const_mul _
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  have he2 : 0 < ε/2 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 hSeries.tendsto_sum_nat (ε/2) he2)
  have heven := hK (2*K) (by omega)
  have hodd := hK (2*K+1) (by omega)
  have h1 := Metric.tendsto_nhds.1 (htr (2*K)) (ε/2) he2
  have h2 := Metric.tendsto_nhds.1 (htr (2*K+1)) (ε/2) he2
  filter_upwards [h1,h2] with n hn1 hn2
  rw [Real.dist_eq,abs_lt] at heven hodd hn1 hn2 ⊢
  have ht := hBounds K n
  constructor <;> linarith

#print axioms poissonTerm912_integral_closed
#print axioms bonferroni912_limit

#print axioms poissonTerm912_integral_hasSum
end
end OSP.Erdos912
