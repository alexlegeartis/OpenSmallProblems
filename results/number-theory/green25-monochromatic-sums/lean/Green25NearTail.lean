import Green25Tail
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
namespace OSP.Green25

theorem binary_cube_count_tail {W : Type*} [Fintype W] [DecidableEq W] (T : Finset W)
    (d : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : (T.card : ℝ) ≤ (Fintype.card W : ℝ) * (4*δ)) :
    ((Finset.univ.filter fun f : Fin d → W =>
      8*δ*(d : ℝ) ≤ ∑ i, if f i ∈ T then (1:ℝ) else 0).card : ℝ) ≤
      (Fintype.card W : ℝ)^d * Real.exp (-δ*d) := by
  classical
  let X (w : W) : ℝ := if w ∈ T then 1 else 0
  let θ := Real.log 2
  have hθ : 0 ≤ θ := Real.log_nonneg (by norm_num)
  have hlt : (5:ℝ)/8 ≤ θ := by linarith only [Real.log_two_gt_d9]
  have he : (∑ w, Real.exp (θ * X w)) = (Fintype.card W : ℝ)+T.card := by
    have hf (w) : Real.exp (θ*X w) = 1 + if w ∈ T then (1:ℝ) else 0 := by
      by_cases h : w ∈ T <;> simp [X,h,θ,Real.exp_log (by norm_num : (0:ℝ)<2)] <;> norm_num
    simp_rw [hf]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hbound : (∑ w, Real.exp (θ * X w)) ≤ (Fintype.card W : ℝ)*Real.exp (4*δ) := by
    rw [he]
    calc
      _ ≤ (Fintype.card W : ℝ)*(1+4*δ) := by linarith only [hT]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (4*δ))
        (by positivity)
  have h0 : 0 ≤ ∑ w, Real.exp (θ*X w) := Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hpow := pow_le_pow_left₀ h0 hbound d
  rw [mul_pow,← Real.exp_nat_mul] at hpow
  have hz := finite_exp_tail (fun f : Fin d → W => ∑ i, X (f i)) (8*δ*d) θ _ hθ
    ((finite_cube_mgf X d θ).le.trans hpow)
  change _ ≤ _ at hz
  refine hz.trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hlt (mul_nonneg hδ (show (0:ℝ) ≤ d by positivity))
  nlinarith only [hmul]

#print axioms binary_cube_count_tail
end OSP.Green25
