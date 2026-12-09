import BorsukSevenMiddleRadiusEnvelope
open scoped BigOperators
namespace OSP.Borsuk

theorem middle_mixed_from_safe
    {r a h L W s t b B : ℝ}
    (hr : 651/1000≤r) (hrU : r≤6576/10000)
    (ha : 0≤a) (har : a≤r) (hh : 0≤h) (hhr : h≤r)
    (hs : 0≤s) (ht : 0≤t) (hsr : s≤r) (htr : t≤r)
    (hL : L≤r^2) (hW : W≤r^2) (hW₂ : W≤1-r^2-2*r*h)
    (hb : 2*r*b=1-2*r^2) (hb0 : 0≤b) (hb1 : b≤1171/10000)
    (hB : B^2+b^2=r^2) (hB0 : 0≤B)
    (hWE : t^2+h^2=W)
    (hSafe : L+r^2+2*a*b+2*(17/200)*s*B≤99999/100000) :
    L+W+2*a*h+2*(17/200)*s*t≤99999/100000 := by
  have hB64 : 64/100≤B := by
    have hrr : (651/1000:ℝ)^2≤r^2 :=
      (sq_le_sq₀ (by norm_num) (by linarith only [hr])).2 hr
    have hb₂ := (sq_le_sq₀ hb0 (by norm_num : (0:ℝ)≤1171/10000)).2 hb1
    apply (sq_le_sq₀ (by norm_num) hB0).mp
    linarith only [hB,hrr,hb₂]
  have hp : 0<B := by linarith only [hB64]
  by_cases ha' : 1/50≤a
  · have hS0 := mul_le_mul (mul_le_mul_of_nonneg_left (hsr.trans hrU) (by norm_num : (0:ℝ)≤17/200)) hb1 hb0 (by norm_num)
    have hb' := mul_le_mul ha' hB64 (by norm_num : (0:ℝ)≤64/100) ha
    have hslope : (17/200)*s*b ≤ a*B := hS0.trans ((by norm_num : (17/200:ℝ)*(6576/10000)*(1171/10000)≤(1/50)*(64/100)).trans hb')
    exact (seven_mixed_lens_join ha har hh hb0 hp hs ht
      (by norm_num : (0:ℝ)≤17/200) hb hB hWE hW hW₂ hslope).trans hSafe
  · have hAt := mul_le_mul (le_of_not_ge ha') (hhr.trans hrU) hh (by norm_num)
    have hSt := mul_le_mul (hsr.trans hrU) (htr.trans hrU) ht (by norm_num)
    have h2 := (sq_le_sq₀ (by linarith only [hr]) (by norm_num : (0:ℝ)≤6576/10000)).2 hrU
    nlinarith only [hAt,hSt,h2,hL,hW]

theorem middle_cap_pair_from_bounds
    {r A B T U S D s t d L W : ℝ}
    (hR : r≤B) (hr : 0≤r) (hT : 0≤T) (hU : 0≤U) (hAt : T≤A) (hDu : U≤D)
    (hs : 0≤s) (ht : 0≤t) (hsS : s≤S) (htD : t≤d)
    (hL : L≤r^2) (hW : W≤r^2)
    (hC : 2*B^2-2*T*U+2*S*d≤99999/100000) :
    L+W-2*A*D+2*s*t≤99999/100000 := by
  have hr₂ := (sq_le_sq₀ hr (hr.trans hR)).2 hR
  have hu := mul_le_mul hAt hDu hU (hT.trans hAt)
  have hv := mul_le_mul hsS htD ht (hs.trans hsS)
  linarith only [hr₂,hL,hW,hu,hv,hC]

#print axioms middle_mixed_from_safe
#print axioms middle_cap_pair_from_bounds
end OSP.Borsuk
