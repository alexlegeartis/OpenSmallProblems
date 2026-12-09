import BorsukSevenThinRectScale
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowT rowH)
namespace OSP.Borsuk.ThinCertificate

theorem seven_thin_slope_positive (b : Fin 14)
    {r R h t v S : ℝ}
    (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hR : 0<R) (h0 : 0≤h) (hH : h≤rowH b) (hRs : R^2+h^2=r^2)
    (ht : t≤rowC b) (hv : (rowT b:ℝ)≤v)
    (hS : 0<S) (hSr : S≤r) :
    0≤v/(2*r*S)-h/(2*r*R)*t := by
  have hrow (b : Fin 14) :
      ((65/100:ℚ)≤rowRLo b ∧ rowRHi b≤66/100 ∧ rowH b≤8/100 ∧
        rowC b≤42/100 ∧ 36/100≤rowT b) := by
    fin_cases b <;> norm_num [rowRLo,rowRHi,rowH,rowC,rowT]
  obtain ⟨a,b',c,d,e⟩ := hrow b
  have hr0 : (65/100:ℝ)≤r := by
    have H := (Rat.cast_le (K:=ℝ)).2 a
    push_cast at H
    exact H.trans hrL
  have hr1 : r≤(66/100:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).2 b'
    push_cast at H
    exact hrH.trans H
  have hh1 : h≤(8/100:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).2 c
    push_cast at H
    exact hH.trans H
  have ht1 : t≤(42/100:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).2 d
    push_cast at H
    exact ht.trans H
  have hv0 : (36/100:ℝ)≤v := by
    have H := (Rat.cast_le (K:=ℝ)).2 e
    push_cast at H
    exact H.trans hv
  have hrp : 0<r := by linarith only [hr0]
  have hR1 : (64/100:ℝ)≤R := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤64/100) hR.le).mp
    have x := (sq_le_sq₀ (by norm_num : (0:ℝ)≤65/100) hrp.le).2 hr0
    have y := (sq_le_sq₀ h0 (by norm_num : (0:ℝ)≤8/100)).2 hh1
    nlinarith only [x,y,hRs]
  have hA : v/(2*r*S)≥(4/10:ℝ) := by
    apply (le_div_iff₀ (by positivity : 0<2*r*S)).2
    have h := mul_le_mul hr1 (hSr.trans hr1) hS.le (by norm_num : (0:ℝ)≤66/100)
    nlinarith only [hv0,h]
  have hB : h/(2*r*R)≤(1/10:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0<2*r*R)).2
    have h := mul_le_mul hr0 hR1 (by norm_num : (0:ℝ)≤64/100) hrp.le
    nlinarith only [hh1,h]
  have hB0 : 0≤h/(2*r*R) := by positivity
  have hprod := (mul_le_mul_of_nonneg_left ht1 hB0).trans
    (mul_le_mul_of_nonneg_right hB (by norm_num : (0:ℝ)≤42/100))
  linarith only [hA,hprod]
#print axioms seven_thin_slope_positive
end OSP.Borsuk.ThinCertificate
