import BorsukSevenUnsafeCutoffs
namespace OSP.Borsuk

theorem seven_unsafe_height {r A L S b B R : ℝ}
    (hr : 651/1000 ≤ r) (hrR : r ≤ R) (hR : R^2 = 3/7)
    (hA0 : 0 ≤ A) (hL : L ≤ r^2) (hS : 0 ≤ S) (hLS : A^2+S^2=L)
    (hb : 2*r*b = 1-2*r^2) (hB : B^2 = r^2-b^2) (hB0 : 0 ≤ B)
    (hunsafe : 1-1/100000 < L+r^2+2*A*b+2*(85/1000)*B*S) :
    390/1000 < A := by
  by_contra! hA1
  have hr0 : 0<r := by linarith
  have hR0 : 0<R := hr0.trans_le hrR
  have hR1 : R ≤ 65466/100000 := by
    by_contra! hh
    nlinarith only [hR,mul_pos (sub_pos.mpr hh) (show 0<R+65466/100000 by positivity)]
  have hrr : r^2 ≤ R^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrR) (show 0≤R+r by positivity)]
  have hbr : b = 1/(2*r)-r := by
    apply (eq_sub_iff_add_eq).2
    apply (eq_div_iff (show 2*r ≠ 0 by positivity)).2
    nlinarith only [hb]
  have hbR : R/6 = 1/(2*R)-R := by
    field_simp [hR0.ne']
    nlinarith only [hR]
  have hdiff : b-R/6 = (R-r)*(1+1/(2*r*R)) := by
    rw [hbr,hbR]
    field_simp [hr0.ne',hR0.ne']
    <;> ring
  have hh₀ : 0 ≤ (R-r) := sub_nonneg.mpr hrR
  have hb0 : R/6 ≤ b := by
    have hh : 0 ≤ (R-r)*(1+1/(2*r*R)) := by positivity
    linarith only [hh,hdiff]
  have hB1 : B ≤ 6455/10000 := by
    by_contra! hf
    have hs := mul_pos (sub_pos.mpr hf) (show 0<B+6455/10000 by linarith)
    have ht := mul_nonneg (sub_nonneg.mpr hb0) (show 0≤b+R/6 by linarith)
    nlinarith only [hs,ht,hB,hrr,hR]
  have hprod : 1/2 < 2*r*R := by
    have hh : (651/1000:ℝ)*(651/1000) ≤ r*R :=
      mul_le_mul hr (hr.trans hrR) (by norm_num) hr0.le
    linarith only [hh]
  have hden : 1/(2*r*R) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hprod])
  have hbinc : A*(1+1/(2*r*R)) ≤ r+R := by
    have hh : A*(1+1/(2*r*R)) ≤ (390/1000)*3 :=
      mul_le_mul hA1 (by linarith only [hden]) (by positivity) (by norm_num)
    linarith only [hh,hr,hrR]
  have hmove : r^2+A*b ≤ 3/7 + A*(R/6) := by
    have hh : A*(b-R/6) ≤ (R-r)*(r+R) := by
      rw [hdiff]
      calc
        _ = (R-r)*(A*(1+1/(2*r*R))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbinc hh₀
    nlinarith only [hh,hR]
  have hS2 : S^2 ≤ 3/7-A^2 := by nlinarith only [hLS,hL,hrr,hR]
  let T : ℝ := 390/1000
  let S0 : ℝ := 52581/100000
  let b0 : ℝ := 10911/100000
  let G0 : ℝ := (85/1000)*(6455/10000)
  have hTan : 2*S0*S ≤ S0^2+3/7-A^2 := by
    dsimp [S0]
    nlinarith only [sq_nonneg (S-52581/100000),hS2]
  have haT : A ≤ T := hA1
  have hdrop : S ≤ (S0^2+3/7-T^2)/(2*S0) + (T/S0)*(T-A) := by
    have h := sq_nonneg (A-T)
    dsimp [S0,T] at *
    nlinarith only [hTan,h]
  have hbG : G0*(T/S0) ≤ b0 := by norm_num [G0,T,S0,b0]
  have hgain : A*b0+G0*S ≤ T*b0+G0*((S0^2+3/7-T^2)/(2*S0)) := by
    have hm := mul_le_mul_of_nonneg_left hdrop (show 0≤G0 by norm_num [G0])
    have hk := mul_le_mul_of_nonneg_right hbG (sub_nonneg.mpr haT)
    nlinarith only [hm,hk]
  have hAb : A*(R/6) ≤ A*b0 := by
    apply mul_le_mul_of_nonneg_left _ hA0
    dsimp [b0]
    linarith only [hR1]
  have hBS : (85/1000)*B*S ≤ G0*S := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB1 (by norm_num)) hS
  have hLast : 2*(3/7)+2*(T*b0+G0*((S0^2+3/7-T^2)/(2*S0))) ≤ 1-1/100000 := by
    norm_num [T,b0,G0,S0]
  linarith only [hunsafe,hL,hmove,hAb,hBS,hgain,hLast]

#print axioms seven_unsafe_height
end OSP.Borsuk
