import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace OSP.PalCircumcontact
theorem synthetic_surface (a b R : ℝ) (ha : 0<a) (hab : a≤b) (hR : 2/3≤R*a) :
    b^2*(1-R*b)≤a^2*(1-R*a) := by
  have hb : 0<b := ha.trans_le hab
  have ht : 0≤a^2+a*b+b^2 := by positivity
  have hk : a+b≤R*(a^2+a*b+b^2) := by
    apply le_of_mul_le_mul_left ?_ ha
    have h := mul_le_mul_of_nonneg_right hR ht
    have hd := mul_nonneg (sub_nonneg.mpr hab) (show 0≤a+2*b by positivity)
    nlinarith only [h,hd]
  have h := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hk)
  nlinarith only [h]

theorem synthetic_edge (x y : ℝ) (hx : 1/2≤x) (hxy : x≤y) (hy : y≤1) :
    y^2*(1-y)^2/(1+y)≤x^2*(1-x)^2/(1+x) := by
  have hp : 0≤y*(1-y) := mul_nonneg (by linarith) (by linarith)
  have h : y*(1-y)≤x*(1-x) := by
    have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0≤x+y-1 by linarith)
    nlinarith only [h]
  have hs := (sq_le_sq₀ hp (hp.trans h)).mpr h
  simp only [mul_pow] at hs
  have hx1 : 0<1+x := by linarith
  have hy1 : 0<1+y := by linarith
  exact (div_le_div_of_nonneg_right hs (by linarith : (0:ℝ)≤1+y)).trans (div_le_div_of_nonneg_left (by positivity) hx1 (by linarith))

#print axioms synthetic_surface
#print axioms synthetic_edge
end OSP.PalCircumcontact
