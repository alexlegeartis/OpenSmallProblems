import BorsukSevenUnsafeHeight
namespace OSP.Borsuk

lemma seven_dot_lower_of_sq_caps {m : ℕ} {x y : Fin m → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : energy x ≤ a^2) (hy : energy y ≤ b^2) :
    -(a*b) ≤ coordinatesDot x y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  change (coordinatesDot x y)^2 ≤ energy x*energy y at hcs
  have hx0 : 0≤energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy0 : 0≤energy y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := hcs.trans (mul_le_mul hx hy hy0 (sq_nonneg a))
  by_contra! hn
  have hp : a*b < -coordinatesDot x y := by linarith
  have hpos := mul_pos (sub_pos.mpr hp)
    (show 0 < -coordinatesDot x y+a*b by nlinarith only [ha,hb,hp,mul_nonneg ha hb])
  nlinarith only [h,hpos]

theorem seven_cap_pair {x y : Fin 6 → ℝ} {A B : ℝ}
    (hA : 390/1000 ≤ A) (hB : 454/1000 ≤ B)
    (hx : energy x+A^2 ≤ 3/7) (hy : energy y+B^2 ≤ 3/7) :
    sqDistance x y+(A-B)^2 < 1 := by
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
  nlinarith only [hx,hy,hd,hab]

theorem seven_unsafe_same_axis_dot {x y : Fin 5 → ℝ} {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hx : energy x+A^2=1) (hy : energy y+B^2=1)
    (htx : energy x ≤ (715/1000)^2) (hty : energy y ≤ (715/1000)^2) :
    -(23/1000) ≤ A*B+coordinatesDot x y := by
  have ha1 : 699/1000 ≤ A := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<699/1000+A by linarith)
    nlinarith only [hh,hx,htx]
  have hb1 : 699/1000 ≤ B := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<699/1000+B by linarith)
    nlinarith only [hh,hy,hty]
  have hprod := mul_le_mul ha1 hb1 (show 0≤(699/1000 : ℝ) by norm_num) hA
  have hd := seven_dot_lower_of_sq_caps (by norm_num) (by norm_num) htx hty
  linarith only [hprod,hd]

theorem seven_unsafe_retained_axis_dot {x y : Fin 5 → ℝ} {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hx : energy x+A^2=1) (hy : energy y+B^2=1)
    (htx : energy x ≤ (715/1000)^2) (hty : energy y ≤ (5/4)*B^2) :
    -(68/1000) ≤ A*B+coordinatesDot x y := by
  have ha1 : 699/1000 ≤ A := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<699/1000+A by linarith)
    nlinarith only [hh,hx,htx]
  have hb1 : 2/3 ≤ B := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<2/3+B by linarith)
    nlinarith only [hh,hy,hty]
  have hy' : energy y ≤ (746/1000)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hb1) (show 0≤B+2/3 by linarith)
    nlinarith only [h,hy]
  have hprod := mul_le_mul ha1 hb1 (show 0≤(2/3 : ℝ) by norm_num) hA
  have hd := seven_dot_lower_of_sq_caps (by norm_num) (by norm_num) htx hy'
  linarith only [hprod,hd]

#print axioms seven_cap_pair
#print axioms seven_unsafe_same_axis_dot
#print axioms seven_unsafe_retained_axis_dot
end OSP.Borsuk
