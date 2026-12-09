import BorsukSevenUniformCover
namespace OSP.Borsuk

theorem seven_same_side_uniform {x y : Fin 6 → ℝ} {A H L W S T ν r : ℝ}
    (hr : 0≤r) (hr2 : r^2≤3/7)
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hW : T^2+H^2=W)
    (hL1 : L≤r^2) (hW1 : W≤r^2)
    (hS : 0≤S) (hT : 0≤T) (hAH : 0≤A*H)
    (hν : 0≤ν) (hν1 : ν≤85/1000)
    (hd : -(ν*S*T)≤coordinatesDot x y) :
    sqDistance x y+(A-H)^2 ≤ sevenMidQ := by
  have hSr : S≤r := by nlinarith only [hL,hL1,hS,hr,sq_nonneg A]
  have hTr : T≤r := by nlinarith only [hW,hW1,hT,hr,sq_nonneg H]
  have hst := mul_le_mul hSr hTr hT hr
  have hνST := mul_le_mul hν1 hst (mul_nonneg hS hT)
    (by norm_num : 0≤(85/1000:ℝ))
  apply seven_pair_uniform_of_dot ex ey hL hW hd
  unfold sevenMidQ
  nlinarith only [hL1,hW1,hAH,hνST,hr2]

theorem seven_cap_uniform {x y : Fin 6 → ℝ} {A B : ℝ}
    (hA : 390/1000 ≤ A) (hB : 454/1000 ≤ B)
    (hx : energy x+A^2 ≤ 3/7) (hy : energy y+B^2 ≤ 3/7) :
    sqDistance x y+(A-B)^2 ≤ sevenMidQ := by
  have hx' : energy x ≤ (52581/100000)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hA) (show 0≤A+390/1000 by linarith)
    nlinarith only [h,hx]
  have hy' : energy y ≤ (47166/100000)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hB) (show 0≤B+454/1000 by linarith)
    nlinarith only [h,hy]
  have hd := seven_dot_lower_of_sq_caps (by norm_num) (by norm_num) hx' hy'
  have hab : (390/1000)*(454/1000) ≤ A*B :=
    mul_le_mul hA hB (by norm_num) (by linarith)
  rw [sqDistance_split]
  unfold sevenMidQ
  nlinarith only [hx,hy,hd,hab]

theorem seven_two_unsafe_uniform {x y : Fin 6 → ℝ} {A H S T : ℝ}
    (hA : 390/1000≤A) (hH : 390/1000≤H)
    (hS : 0≤S) (hT : 0≤T) (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2≤3/7) (hW : T^2+H^2≤3/7)
    (hd : -((23/1000)*S*T)≤coordinatesDot x y) :
    sqDistance x y+(A-H)^2 ≤ sevenMidQ := by
  have hA2 := pow_le_pow_left₀ (by norm_num : 0≤(390/1000:ℝ)) hA 2
  have hH2 := pow_le_pow_left₀ (by norm_num : 0≤(390/1000:ℝ)) hH 2
  have hS' : S ≤ 526/1000 := by nlinarith only [hL,hA2,hS]
  have hT' : T ≤ 526/1000 := by nlinarith only [hW,hH2,hT]
  have hst := mul_le_mul hS' hT' hT (by norm_num : 0≤(526/1000:ℝ))
  have hah := mul_le_mul hA hH (by norm_num : 0≤(390/1000:ℝ)) (by linarith only [hA])
  apply seven_pair_uniform_of_dot ex ey rfl rfl hd
  unfold sevenMidQ
  nlinarith only [hL,hW,hst,hah]

#print axioms seven_same_side_uniform
#print axioms seven_cap_uniform
#print axioms seven_two_unsafe_uniform
end OSP.Borsuk
