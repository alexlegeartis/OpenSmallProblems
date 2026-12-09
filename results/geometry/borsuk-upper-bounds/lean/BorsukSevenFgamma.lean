import BorsukSevenLensMixed
namespace OSP.Borsuk

theorem seven_Fgamma_bound {r A L S b B R : ℝ}
    (hr : 651/1000 ≤ r) (hrR : r ≤ R) (hR : R^2 = 3/7)
    (hA0 : 0 ≤ A) (hL : L ≤ r^2) (hS : 0 ≤ S) (hLS : A^2+S^2=L)
    (hb : 2*r*b = 1-2*r^2) (hB : B^2 = r^2-b^2) (hB0 : 0 ≤ B)
    (hA1 : A ≤ 454/1000) :
    L+r^2+2*A*b+2*(68/1000)*B*S ≤ 999/1000 := by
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
  have hprod : 2/3 < 2*r*R := by
    have hh : (651/1000:ℝ)*(651/1000) ≤ r*R :=
      mul_le_mul hr (hr.trans hrR) (by norm_num) hr0.le
    linarith only [hh]
  have hden : 1/(2*r*R) ≤ 3/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hprod])
  have hbinc : A*(1+1/(2*r*R)) ≤ r+R := by
    have hh : A*(1+1/(2*r*R)) ≤ (454/1000)*(5/2) :=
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
  let T : ℝ := 454/1000
  let S0 : ℝ := 47166/100000
  let b0 : ℝ := 10911/100000
  let G0 : ℝ := (68/1000)*(6455/10000)
  have hTan : 2*S0*S ≤ S0^2+3/7-A^2 := by
    dsimp [S0]
    nlinarith only [sq_nonneg (S-47166/100000),hS2]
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
  have hBS : (68/1000)*B*S ≤ G0*S := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB1 (by norm_num)) hS
  have hLast : 2*(3/7)+2*(T*b0+G0*((S0^2+3/7-T^2)/(2*S0))) ≤ 999/1000 := by
    norm_num [T,b0,G0,S0]
  linarith only [hL,hmove,hAb,hBS,hgain,hLast]

theorem seven_Fmu_join_slope {r A S ν b B : ℝ}
    (hr : 651/1000 ≤ r) (hb0 : 0≤b) (hb1 : b≤1171/10000)
    (hB0 : 0≤B) (hB : B^2+b^2=r^2)
    (hA : 1/50≤A) (hS : 0≤S) (hS1 : S≤655/1000)
    (hν : 0≤ν) (hν1 : ν≤85/1000) : ν*S*b ≤ A*B := by
  have hB1 : 64/100≤B := by
    by_contra! hh
    have ht := mul_pos (sub_pos.mpr hh) (show 0<64/100+B by linarith)
    have hb2 := mul_nonneg (sub_nonneg.mpr hb1) (show 0≤1171/10000+b by linarith)
    have hr2 := mul_nonneg (sub_nonneg.mpr hr) (show 0≤r+651/1000 by linarith)
    nlinarith only [ht,hb2,hr2,hB]
  have hl := mul_le_mul (mul_le_mul hν1 hS1 hS (by norm_num)) hb1 hb0 (by norm_num)
  have hr := mul_le_mul hA hB1 (by norm_num) (by linarith)
  linarith only [hl,hr]

#print axioms seven_Fmu_join_slope
#print axioms seven_Fgamma_bound
end OSP.Borsuk
