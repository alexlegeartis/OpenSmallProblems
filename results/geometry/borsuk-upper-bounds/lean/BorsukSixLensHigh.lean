import BorsukSixLensLow
namespace OSP.Borsuk

theorem six_same_sign_scalar {mu a b u v ip : ℝ}
    (hm : 0 ≤ mu) (hab : 0 ≤ a*b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7) (hi : -mu ≤ ip) :
    dist8 a b u v ip ≤ (6/7:ℝ)*(1+mu) := by
  have hI := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*u*v by positivity)
  have hUV : 2*u*v ≤ 6/7 := by nlinarith only [hU,hV,sq_nonneg a,sq_nonneg b,sq_nonneg (u-v)]
  have hM := mul_le_mul_of_nonneg_left hUV hm
  unfold dist8
  nlinarith only [hab,hI,hU,hV,hM]

theorem six_high_pair_scalar {t mu a b u v ip : ℝ}
    (ht : 0 ≤ t) (hm : 0 ≤ mu) (ha : t ≤ a) (hb : t ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7) (hi : -mu ≤ ip) :
    dist8 a b u v ip ≤ 2*(1+mu)*((3/7:ℝ)-t^2) := by
  have ha' : (a-t)^2+u^2 ≤ (3/7:ℝ)-t^2 := by nlinarith only [hU,mul_nonneg ht (sub_nonneg.mpr ha)]
  have hb' : (b-t)^2+v^2 ≤ (3/7:ℝ)-t^2 := by nlinarith only [hV,mul_nonneg ht (sub_nonneg.mpr hb)]
  have hI := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*u*v by positivity)
  have hUV : 2*u*v ≤ 2*((3/7:ℝ)-t^2) :=
    by nlinarith only [ha',hb',sq_nonneg (a-t),sq_nonneg (b-t),sq_nonneg (u-v)]
  have hM := mul_le_mul_of_nonneg_left hUV hm
  have hab := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  unfold dist8
  nlinarith only [ha',hb',hI,hM,hab]

theorem six_mixed_high_scalar {t W mu A B a b u v ip : ℝ}
    (ht : 0 ≤ t) (hW : 0 ≤ W) (hm : 0 ≤ mu) (ha : t ≤ a) (hb : W ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7)
    (hAA : (3/7:ℝ)-t^2 ≤ A^2) (hBB : (3/7:ℝ)-W^2 ≤ B^2)
    (hi : -mu ≤ ip) :
    dist8 a b u v ip ≤ (6/7:ℝ)-2*t*W+2*mu*A*B := by
  have ha' := pow_le_pow_left₀ ht ha 2
  have hb' := pow_le_pow_left₀ hW hb 2
  have hu' : u ≤ A := by nlinarith only [hU,ha',hAA,hu,hA]
  have hv' : v ≤ B := by nlinarith only [hV,hb',hBB,hv,hB]
  have hI := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*u*v by positivity)
  have hM := mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' hv hA) (show 0 ≤ 2*mu by positivity)
  have hW' := mul_le_mul ha hb hW (ht.trans ha)
  unfold dist8
  nlinarith only [hU,hV,hI,hM,hW']

theorem six_high_original {a b u v ip : ℝ}
    (ha : 73/200 ≤ a) (hb : 73/200 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7)
    (hi : -(2/3:ℝ) ≤ ip) : dist8 a b u v ip ≤ 985/1000 :=
  (six_high_pair_scalar (by norm_num) (by norm_num) ha hb hu hv hU hV hi).trans (by norm_num)

theorem six_high_extra_middle {a b u v ip : ℝ}
    (ha : 73/200 ≤ a) (hb : 73/200 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7)
    (hi : -1+6*(81/250:ℝ)^2 ≤ ip) : dist8 a b u v ip ≤ 81/100 := by
  have hi' : -(1-6*(81/250:ℝ)^2) ≤ ip := by linarith only [hi]
  have h := six_high_pair_scalar (mu:=1-6*(81/250:ℝ)^2)
    (by norm_num) (by norm_num) ha hb hu hv hU hV hi'
  exact h.trans (by norm_num)

theorem six_high_extra_top {a b u v ip : ℝ}
    (ha : 73/200 ≤ a) (hb : 3/5 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7)
    (hi : -1 ≤ ip) : dist8 a b u v ip ≤ 705/1000 := by
  have h := six_mixed_high_scalar (A:=54346/100000) (B:=26187/100000)
    (by norm_num) (by norm_num) (by norm_num) ha hb hu hv (by norm_num) (by norm_num) hU hV
    (by norm_num) (by norm_num) hi
  exact h.trans (by norm_num)

theorem six_high_extra_odd {a b u v ip : ℝ}
    (ha : 73/200 ≤ a) (hb : 53/125 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7)
    (hi : -Real.sqrt (1-3*(81/250:ℝ)^2) ≤ ip) : dist8 a b u v ip ≤ 997/1000 := by
  have hL : Real.sqrt (1-3*(81/250:ℝ)^2) ≤ (82770/100000:ℝ) := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have hi' : -(82770/100000:ℝ) ≤ ip := by linarith only [hi,hL]
  have h := six_mixed_high_scalar (mu:=82770/100000) (A:=54346/100000) (B:=49880/100000)
    (by norm_num) (by norm_num) (by norm_num) ha hb hu hv (by norm_num) (by norm_num) hU hV
    (by norm_num) (by norm_num) hi'
  exact h.trans (by norm_num)

theorem six_high_all {a b u v ip : ℝ}
    (ha : 53/125 ≤ a) (hb : 53/125 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : a^2+u^2 ≤ 3/7) (hV : b^2+v^2 ≤ 3/7)
    (hi : -1 ≤ ip) : dist8 a b u v ip ≤ 996/1000 :=
  (six_high_pair_scalar (by norm_num) (by norm_num) ha hb hu hv hU hV hi).trans (by norm_num)

#print axioms six_high_extra_odd
#print axioms six_high_extra_top
#print axioms six_high_all
end OSP.Borsuk
