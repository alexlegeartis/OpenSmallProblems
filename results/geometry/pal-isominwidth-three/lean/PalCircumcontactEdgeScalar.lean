import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OSP.PalCircumcontact
noncomputable section

def edgeF (h : ℝ) := (1-h)^2/(h*(1+h))
def edgeG (h x : ℝ) := x^2/(h+x)

theorem edgeG_mono (h x y : ℝ) (hh : 0<h) (hx : 0≤x) (hxy : x≤y) :
    edgeG h x≤edgeG h y := by
  have hy := hx.trans hxy
  unfold edgeG
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h1 := mul_nonneg (sub_nonneg.mpr hxy) (show 0≤h*(x+y)+x*y by positivity)
  nlinarith only [h1]

theorem edgeG_midpoint (h x y : ℝ) (hh : 0<h) (hx : 0≤x) (hy : 0≤y) :
    2*edgeG h ((x+y)/2)≤edgeG h x+edgeG h y := by
  unfold edgeG
  have hxy : 0<h+(x+y)/2 := by positivity
  have hX : 0<h+x := by positivity
  have hY : 0<h+y := by positivity
  have hx' : 0<h+x+(0:ℝ) := by simpa using hX
  have hn : 0≤(h+(x+y)/2)*(h+x)*(h+y) := by positivity
  apply le_of_mul_le_mul_left ?_ (show 0<(h+(x+y)/2)*(h+x)*(h+y) by positivity)
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg (x-y))]

theorem edge_cap_pair_scalar (h x y : ℝ) (hh : 0<h) (hh' : h≤1) (hx : 0≤x) (hy : 0≤y)
    (hW : 1-h≤x+y) : h*edgeF h≤edgeG h x+edgeG h y := by
  have hm := edgeG_mono h ((1-h)/2) ((x+y)/2) hh (by linarith) (by linarith)
  have hJ := edgeG_midpoint h x y hh hx hy
  have he : h*edgeF h=2*edgeG h ((1-h)/2) := by
    unfold edgeF edgeG
    have hh1 : 1+h≠0 := by positivity
    rw [show h+(1-h)/2=(1+h)/2 by ring]
    field_simp [hh.ne',hh1] <;> ring
  rw [he]
  linarith only [hm,hJ]

theorem edgeF_decreasing (x y : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    edgeF y≤edgeF x := by
  unfold edgeF
  have hy' := hx.trans_le hxy
  have h1 : (1-y)^2≤(1-x)^2 := (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
  have h2 : x*(1+x)≤y*(1+y) := mul_le_mul hxy (by linarith) (by positivity) hy'.le
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2)

def edgeSlope (x : ℝ) := -(1/x^2)+4/(1+x)^2

theorem edgeF_support (x y : ℝ) (hx : 0<x) (hx' : x≤1) (hy : 0<y) (hy' : y≤1) :
    edgeF x+edgeSlope x*(y-x)≤edgeF y := by
  have hD : 0<x^2*y := by positivity
  have hD' : 0<(1+x)^2*(1+y) := by positivity
  have h1 : 4*x^2≤(1+x)^2 := (sq_le_sq₀
    (show 0≤2*x by positivity) (show 0≤1+x by positivity)).2 (by linarith) |>.trans_eq' (by ring)
  have h2 : 4*(x^2*y)≤(1+x)^2*(1+y) := by
    have h := mul_le_mul h1 (show y≤1+y by linarith) hy.le (sq_nonneg _)
    nlinarith only [h]
  have h3 : 4/((1+x)^2*(1+y))≤1/(x^2*y) := by
    apply (div_le_div_iff₀ hD' hD).2
    linarith only [h2]
  have h := mul_nonneg (sq_nonneg (y-x)) (sub_nonneg.mpr h3)
  have hEq : edgeF y-edgeF x-edgeSlope x*(y-x) =
      (y-x)^2*(1/(x^2*y)-4/((1+x)^2*(1+y))) := by
    unfold edgeF edgeSlope
    field_simp
    ring
  linarith only [h,hEq]

theorem edgeF_jensen_three (a b c : ℝ) (ha : a∈Set.Ioc (0:ℝ) 1) (hb : b∈Set.Ioc (0:ℝ) 1)
    (hc : c∈Set.Ioc (0:ℝ) 1) : 3*edgeF ((a+b+c)/3)≤edgeF a+edgeF b+edgeF c := by
  let x := (a+b+c)/3
  have hx : 0<x := by have := ha.1; have := hb.1; have := hc.1; dsimp [x]; linarith
  have hx' : x≤1 := by have := ha.2; have := hb.2; have := hc.2; dsimp [x]; linarith
  have hh1 := edgeF_support x a hx hx' ha.1 ha.2
  have hh2 := edgeF_support x b hx hx' hb.1 hb.2
  have hh3 := edgeF_support x c hx hx' hc.1 hc.2
  have he : edgeSlope x*(a-x)+edgeSlope x*(b-x)+edgeSlope x*(c-x)=0 := by
    have hh : a+b+c=3*x := by dsimp [x]; ring
    linear_combination (edgeSlope x)*hh
  change 3*edgeF x≤_
  linarith only [hh1,hh2,hh3,he]

#print axioms edge_cap_pair_scalar
#print axioms edgeF_jensen_three
end
end OSP.PalCircumcontact
