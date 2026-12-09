import BorsukSevenLensChart
namespace OSP.Borsuk

theorem seven_unsafe_cutoffs {r A L S b B u h : ℝ}
    (hr : 651/1000 ≤ r) (hr2 : r^2 ≤ 3/7)
    (hell : 1-2*r^2 ≤ 381/2500)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 454/1000) (hA2 : A ≤ r)
    (hL : L ≤ r^2) (hS : 0 ≤ S) (hLS : A^2+S^2=L)
    (hb : 2*r*b = 1-2*r^2) (hB : B^2 = r^2-b^2) (hB0 : 0 ≤ B)
    (hunsafe : 1-1/100000 < L+r^2+2*A*b+2*(85/1000)*B*S)
    (hu : S*u = (1-L-r^2)/2 - A*b) (hh : S*h = A/(2*r)) :
    405/1000 < L ∧ 445/1000 < S ∧ 0 ≤ u ∧ u ≤ 549/10000 ∧ 0 ≤ h ∧ h ≤ 784/1000 := by
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 655/1000 := by
    by_contra! hf
    nlinarith only [hr2,mul_pos (sub_pos.mpr hf) (show 0 < r+655/1000 by linarith)]
  have hb0 : 109/1000 ≤ b := by
    by_contra! hf
    have h := mul_lt_mul_of_pos_left hf (show 0<2*r by positivity)
    linarith only [hb,h,hr1,hr2]
  have hb1 : b ≤ 1171/10000 := by
    by_contra! hf
    have h := mul_lt_mul_of_pos_left hf (show 0<2*r by positivity)
    linarith only [hb,h,hr,hell]
  let G := 85/1000*B
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hG1 : G ≤ 5488/100000 := by
    by_contra! hf
    have hs := mul_pos (sub_pos.mpr hf) (show 0<G+5488/100000 by linarith)
    have hs' := mul_nonneg (sub_nonneg.mpr hb0) (show 0≤b+109/1000 by linarith)
    dsimp [G] at hs
    nlinarith only [hB,hr2,hs,hs']
  have hL1 : 405/1000 < L := by
    by_contra! hf
    have hz : 832/10000 < A*b+G*S := by
      dsimp [G]
      linarith only [hunsafe,hf,hr2]
    have hc : (A*b+G*S)^2 ≤ L*(b^2+G^2) := by
      rw [← hLS]
      nlinarith only [sq_nonneg (A*G-S*b)]
    have hbG : b^2+G^2 ≤ (1171/10000)^2+(5488/100000)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb1) (show 0≤1171/10000+b by linarith),
        mul_nonneg (sub_nonneg.mpr hG1) (show 0≤5488/100000+G by linarith)]
    have hL0 : 0≤L := by rw [←hLS]; positivity
    have hU : L*(b^2+G^2) ≤ (405/1000)*((1171/10000)^2+(5488/100000)^2) :=
      mul_le_mul hf hbG (by positivity) (by norm_num)
    have hh := mul_pos (sub_pos.mpr hz) (show 0<(A*b+G*S)+832/10000 by linarith)
    nlinarith only [hc,hU,hh]
  have hS1 : 445/1000 < S := by
    by_contra! hf
    have ha := mul_nonneg (sub_nonneg.mpr hA1) (show 0≤454/1000+A by linarith)
    have hs := mul_nonneg (sub_nonneg.mpr hf) (show 0≤445/1000+S by linarith)
    nlinarith only [ha,hs,hLS,hL1]
  have hS0 : 0<S := by linarith
  have hu0 : 0≤u := by
    have hab := mul_le_mul_of_nonneg_right hA2 (show 0≤b by linarith)
    have hu0' : 0≤S*u := by linarith only [hu,hL,hb,hab]
    exact nonneg_of_mul_nonneg_right hu0' hS0
  have hu1 : u ≤ 549/10000 := by
    apply le_of_mul_le_mul_left _ hS0
    have hhx := mul_le_mul_of_nonneg_right hG1 hS
    dsimp [G] at hhx
    linarith only [hu,hunsafe,hhx,hS1]
  have hh0 : 0≤h := nonneg_of_mul_nonneg_right (by rw [hh]; positivity) hS0
  have hh1 : h ≤ 784/1000 := by
    have hden : 0 < 2*r*S := by positivity
    have hc : h*(2*r*S)=A := by
      calc
        _ = 2*r*(S*h) := by ring
        _ = _ := by rw [hh]; field_simp [hr0.ne']
    have hd : (2*(651/1000)*(445/1000)) ≤ 2*r*S := by
      have hm := mul_le_mul hr hS1.le (show 0≤445/1000 by norm_num) hr0.le
      linarith only [hm]
    apply le_of_mul_le_mul_right _ hden
    rw [hc]
    linarith only [hd,hA1]
  exact ⟨hL1,hS1,hu0,hu1,hh0,hh1⟩

#print axioms seven_unsafe_cutoffs
end OSP.Borsuk
