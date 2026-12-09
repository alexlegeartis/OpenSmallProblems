import BorsukSevenMixedClosure
namespace OSP.Borsuk

theorem seven_same_side_pair {x y : Fin 6 → ℝ} {A H L W S T ν r : ℝ}
    (hr : 0≤r) (hr2 : r^2≤3/7)
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hW : T^2+H^2=W)
    (hL1 : L≤r^2) (hW1 : W≤r^2)
    (hS : 0≤S) (hT : 0≤T) (hAH : 0≤A*H)
    (hν : 0≤ν) (hν1 : ν≤85/1000)
    (hd : -(ν*S*T)≤coordinatesDot x y) :
    sqDistance x y+(A-H)^2 < 1 := by
  have hSr : S≤r := by nlinarith only [hL,hL1,hS,hr,sq_nonneg A]
  have hTr : T≤r := by nlinarith only [hW,hW1,hT,hr,sq_nonneg H]
  have hst := mul_le_mul hSr hTr hT hr
  have hνST := mul_le_mul hν1 hst (mul_nonneg hS hT)
    (by norm_num : 0≤(85/1000:ℝ))
  apply seven_pair_from_two_heights ex ey hL hW hd
  nlinarith only [hL1,hW1,hAH,hνST,hr2]

theorem seven_below_pole_gamma_pair {x y : Fin 6 → ℝ} {r A H L W S T b B R : ℝ}
    (hr : 651/1000≤r) (hrR : r≤R) (hR : R^2=3/7)
    (hA : 0≤A) (hAm : A≤454/1000) (hAr : A≤r) (hH : 0≤H)
    (hb : 0≤b) (hb1 : b≤1171/10000) (hB : 0<B) (hS : 0≤S) (hT : 0≤T)
    (hbEq : 2*r*b=1-2*r^2) (hBEq : B^2+b^2=r^2)
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hL1 : L≤r^2)
    (hW : T^2+H^2=W) (hW1 : W≤r^2) (hW2 : W≤1-r^2-2*r*H)
    (hd : -((68/1000)*S*T)≤coordinatesDot x y) :
    sqDistance x y+(A-(-H))^2 < 1 := by
  have hr0 : 0≤r := by linarith only [hr]
  have hr2 : r^2≤3/7 := (pow_le_pow_left₀ hr0 hrR 2).trans hR.le
  have hS1 : S≤655/1000 := by nlinarith only [hL1,hr2,hL,sq_nonneg A,hS]
  have hT1 : T≤655/1000 := by nlinarith only [hW1,hr2,hW,sq_nonneg H,hT]
  have hH1 : H≤655/1000 := by nlinarith only [hW1,hr2,hW,sq_nonneg T,hH]
  apply seven_mixed_below_pole_distance hr hr2 hA hAr hH hb hb1 hB hS hS1 hT hT1 hH1
    (by norm_num) (by norm_num) hbEq hBEq ex ey hL hL1 hW hW1 hW2 hd
  intro _
  have hb' : B^2=r^2-b^2 := by linarith only [hBEq]
  have hL' : A^2+S^2=L := by linarith only [hL]
  have hh := seven_Fgamma_bound hr hrR hR hA hL1 hS hL' hbEq hb' hB.le hAm
  calc
    _ = L+r^2+2*A*b+2*(68/1000)*B*S := by ring
    _ ≤ 999/1000 := hh
    _ < 1 := by norm_num

theorem seven_below_pole_mu_pair {x y : Fin 6 → ℝ} {r A H L W S T b B : ℝ}
    (hr : 651/1000≤r) (hr2 : r^2≤3/7)
    (hA : 0≤A) (hAr : A≤r) (hH : 0≤H)
    (hb : 0≤b) (hb1 : b≤1171/10000) (hB : 0<B) (hS : 0≤S) (hT : 0≤T)
    (hbEq : 2*r*b=1-2*r^2) (hBEq : B^2+b^2=r^2)
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hL1 : L≤r^2)
    (hW : T^2+H^2=W) (hW1 : W≤r^2) (hW2 : W≤1-r^2-2*r*H)
    (hsafe : L+r^2+2*A*b+2*(85/1000)*S*B<1)
    (hd : -((85/1000)*S*T)≤coordinatesDot x y) :
    sqDistance x y+(A-(-H))^2 < 1 := by
  have hS1 : S≤655/1000 := by nlinarith only [hL1,hr2,hL,sq_nonneg A,hS]
  have hT1 : T≤655/1000 := by nlinarith only [hW1,hr2,hW,sq_nonneg H,hT]
  have hH1 : H≤655/1000 := by nlinarith only [hW1,hr2,hW,sq_nonneg T,hH]
  exact seven_mixed_below_pole_distance hr hr2 hA hAr hH hb hb1 hB hS hS1 hT hT1 hH1
    (by norm_num) (by norm_num) hbEq hBEq ex ey hL hL1 hW hW1 hW2 hd (fun _ => hsafe)

#print axioms seven_same_side_pair
#print axioms seven_below_pole_gamma_pair
#print axioms seven_below_pole_mu_pair
end OSP.Borsuk
