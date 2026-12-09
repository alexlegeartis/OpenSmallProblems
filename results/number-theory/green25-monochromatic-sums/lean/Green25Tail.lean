import Green25Conditional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators
namespace OSP.Green25

theorem finite_exp_tail {W : Type*} [Fintype W] (X : W → ℝ) (a θ K : ℝ)
    (hθ : 0 ≤ θ) (hmgf : (∑ w, Real.exp (θ * X w)) ≤ K) :
    ((Finset.univ.filter fun w => a ≤ X w).card : ℝ) ≤ K * Real.exp (-θ*a) := by
  classical
  let U := Finset.univ.filter (fun w => a ≤ X w)
  have hsum : (U.card : ℝ) * Real.exp (θ*a) ≤ ∑ w ∈ U, Real.exp (θ*X w) := by
    calc
      _ = ∑ _w ∈ U, Real.exp (θ*a) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun w hw =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 hθ))
  have hall := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    (fun w _ _ => (Real.exp_pos (θ*X w)).le)
  have h := hsum.trans (hall.trans hmgf)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-θ*a)).le
  rw [mul_assoc, ← Real.exp_add] at hh
  have hh0 : θ*a + -θ*a = 0 := by ring
  rw [hh0,Real.exp_zero,mul_one] at hh
  exact hh

theorem symmetric_small_mgf {W : Type*} [Fintype W]
    (e : W ≃ W) (X : W → ℝ) (hneg : ∀ w, X (e w) = -X w)
    (hb : ∀ w, |X w| ≤ 1/4) (θ : ℝ) :
    (∑ w, Real.exp (θ*X w)) ≤ (Fintype.card W : ℝ) * Real.exp (θ^2/32) := by
  have he : (∑ w, Real.exp (θ*X w)) = ∑ w, Real.exp (-(θ*X w)) := by
    calc
      _ = ∑ w, Real.exp (θ*X (e w)) := (Equiv.sum_comp e _).symm
      _ = _ := by simp [hneg,mul_neg]
  have hc : (∑ w, Real.cosh (θ*X w)) = ∑ w, Real.exp (θ*X w) := by
    simp_rw [Real.cosh_eq]
    rw [← Finset.sum_div,Finset.sum_add_distrib,← he]
    ring
  rw [← hc]
  calc
    _ ≤ ∑ _w : W, Real.exp (θ^2/32) := by
      refine Finset.sum_le_sum (fun w _ => (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_))
      have ha := abs_nonneg (X w)
      have hq : (X w)^2 ≤ 1/16 := by nlinarith [sq_abs (X w),hb w]
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg θ)]
    _ = _ := by simp [nsmul_eq_mul]

theorem finite_cube_mgf {W : Type*} [Fintype W] (X : W → ℝ) (d : ℕ) (θ : ℝ) :
    (∑ f : Fin d → W, Real.exp (θ*∑ i, X (f i))) = (∑ w, Real.exp (θ*X w))^d := by
  rw [Finset.sum_pow']
  simp only [Finset.mul_sum,Real.exp_sum, Fintype.piFinset_univ]

theorem symmetric_cube_hoeffding {W : Type*} [Fintype W]
    (e : W ≃ W) (X : W → ℝ) (hneg : ∀ w, X (e w) = -X w)
    (hb : ∀ w, |X w| ≤ 1/4) (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 ≤ a) :
    ((Finset.univ.filter (fun f : Fin d → W => a ≤ ∑ i, X (f i))).card : ℝ) ≤
      (Fintype.card W : ℝ)^d * Real.exp (-8*a^2/(d : ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let θ := 16*a/d
  have hθ : 0 ≤ θ := by positivity
  have hmgf := symmetric_small_mgf e X hneg hb θ
  have h0 : 0 ≤ ∑ w, Real.exp (θ * X w) := Finset.sum_nonneg (fun w _ => (Real.exp_pos _).le)
  have hm := pow_le_pow_left₀ h0 hmgf d
  rw [mul_pow, ← Real.exp_nat_mul] at hm
  have hz := finite_exp_tail (fun f : Fin d → W => ∑ i, X (f i)) a θ _ hθ
    ((finite_cube_mgf X d θ).le.trans hm)
  convert hz using 1
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp [θ]
  field_simp
  ring

#print axioms symmetric_cube_hoeffding
end OSP.Green25
