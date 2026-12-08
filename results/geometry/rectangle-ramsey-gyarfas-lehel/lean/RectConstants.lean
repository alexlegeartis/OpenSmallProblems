import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace OSP.RectRamsey
noncomputable section

def roundFactor (g : ℝ) : ℝ :=
  2 * (1 + 8 * Real.log (12 * Real.exp 1 * (24 : ℝ) ^ (1 / 4 : ℝ) * g))

theorem roundFactor_nonneg {g : ℝ} (hg : 1 ≤ g) : 0 ≤ roundFactor g := by
  have he : 1 ≤ Real.exp (1 : ℝ) := by
    simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have hp : (1 : ℝ) ≤ (24 : ℝ) ^ (1/4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have harg : 1 ≤ 12 * Real.exp 1 * (24 : ℝ) ^ (1/4 : ℝ) * g := by
    have h₁ : (1 : ℝ) ≤ 12 * Real.exp 1 := by linarith
    have h₂ : (1 : ℝ) ≤ 12 * Real.exp 1 * (24 : ℝ) ^ (1/4 : ℝ) := one_le_mul_of_one_le_of_one_le h₁ hp
    exact one_le_mul_of_one_le_of_one_le h₂ hg
  have hlog := Real.log_nonneg harg
  unfold roundFactor
  linarith

theorem inverse_square_ge_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    1 ≤ (c^2)⁻¹ := by
  have h₁ : 0 < c^2 := sq_pos_of_pos hc
  have h₂ : c^2 ≤ 1 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  rwa [← one_div, le_div_iff₀ h₁, one_mul]

theorem round_scale {g f v t : ℝ}
    (hg : 1 ≤ g) (hf : f ≤ g*v) (ht : t ≤ roundFactor g * f) :
    t ≤ (g * roundFactor g) * v := by
  calc
    t ≤ roundFactor g * f := ht
    _ ≤ roundFactor g * (g*v) := mul_le_mul_of_nonneg_left hf (roundFactor_nonneg hg)
    _ = _ := by ring

theorem inverse_sqrt_from_product {n a w B : ℝ}
    (_hn : 0 ≤ n) (ha : 0 ≤ a) (hw : 0 ≤ w) (hB : 0 < B)
    (h : n ≤ B*a*w) :
    (Real.sqrt B)⁻¹ * Real.sqrt n ≤ max a w := by
  have h₁ : a*w ≤ (max a w)^2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hw (ha.trans (le_max_left _ _))
  have hs : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  have hm : 0 ≤ max a w := ha.trans (le_max_left _ _)
  have hlimit : n ≤ (Real.sqrt B * max a w)^2 := by
    rw [mul_pow, Real.sq_sqrt hB.le]
    exact h.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h₁ hB.le)
  have hrt : Real.sqrt n ≤ Real.sqrt B * max a w :=
    (Real.sqrt_le_iff.2 ⟨mul_nonneg hs.le hm, hlimit⟩)
  rw [← div_eq_inv_mul, div_le_iff₀ hs, mul_comm]
  exact hrt

def loglogShift (x : ℝ) : ℝ := Real.log (Real.log (Real.exp (Real.exp 1) + x))

theorem loglogShift_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    loglogShift x ≤ loglogShift y := by
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hx' : 0 < Real.exp (Real.exp 1)+x := add_pos_of_pos_of_nonneg (Real.exp_pos _) hx
  have hx'' : 0 < Real.log (Real.exp (Real.exp 1)+x) := by
    have hlow : Real.log (Real.exp (Real.exp 1)) ≤ Real.log (Real.exp (Real.exp 1)+x) :=
      Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hx)
    rw [Real.log_exp] at hlow
    exact he.trans_le hlow
  exact Real.log_le_log hx'' (Real.log_le_log hx' (add_le_add_right hxy _))

theorem loglogShift_one_le {x : ℝ} (hx : 0 ≤ x) : 1 ≤ loglogShift x := by
  have h := loglogShift_mono (x:=0) (y:=x) le_rfl hx
  simpa [loglogShift, Real.log_exp] using h

theorem logarithmic_ramsey {n a w A : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hw : 0 ≤ w) (haw : a ≤ n)
    (hA : 1 ≤ A) (h : n ≤ A * loglogShift a * a * w) :
    Real.sqrt (n/(A*loglogShift n)) ≤ max a w := by
  have hp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hd : 0 < A*loglogShift n := mul_pos hp (lt_of_lt_of_le zero_lt_one (loglogShift_one_le hn))
  have ham : a*w ≤ (max a w)^2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hw (ha.trans (le_max_left _ _))
  apply Real.sqrt_le_iff.2
  refine ⟨ha.trans (le_max_left _ _), (div_le_iff₀ hd).2 ?_⟩
  calc
    n ≤ A * loglogShift a * a * w := h
    _ = (A * loglogShift a) * (a*w) := by ring
    _ ≤ (A * loglogShift n) * (a*w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (loglogShift_mono ha haw) hp.le) (mul_nonneg ha hw)
    _ ≤ (A * loglogShift n) * (max a w)^2 := mul_le_mul_of_nonneg_left ham hd.le
    _ = _ := mul_comm _ _

#print axioms round_scale
#print axioms inverse_sqrt_from_product
#print axioms logarithmic_ramsey
end
end OSP.RectRamsey
