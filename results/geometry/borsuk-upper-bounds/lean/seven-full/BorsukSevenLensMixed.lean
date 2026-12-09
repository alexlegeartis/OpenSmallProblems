import BorsukSevenReassignBounds
namespace OSP.Borsuk

/-- The mixed-height lens upper bound is maximized at the horizontal join. -/
theorem seven_mixed_lens_join {L W r A H b B S T ν : ℝ}
    (hA : 0≤A) (hAr : A≤r) (hH : 0≤H) (hb : 0≤b)
    (hB : 0<B) (hS : 0≤S) (hT : 0≤T) (hν : 0≤ν)
    (hbEq : 2*r*b=1-2*r^2) (hBEq : B^2+b^2=r^2)
    (hWEq : T^2+H^2=W) (hW1 : W≤r^2) (hW2 : W≤1-r^2-2*r*H)
    (hslope : ν*S*b≤A*B) :
    L+W+2*A*H+2*ν*S*T ≤ L+r^2+2*A*b+2*ν*S*B := by
  have hνS := mul_nonneg hν hS
  by_cases hhb : H≤b
  · by_cases hTB : T≤B
    · have hshape := mul_le_mul_of_nonneg_left hTB hνS
      have hheight := mul_le_mul_of_nonneg_left hhb hA
      linarith only [hW1,hshape,hheight]
    · have hBT : B≤T := (lt_of_not_ge hTB).le
      have hu : (T-B)*(T+B)≤(b-H)*(b+H) := by nlinarith only [hBEq,hWEq,hW1]
      have hl := mul_le_mul_of_nonneg_left (show 2*B≤T+B by linarith) (sub_nonneg.mpr hBT)
      have hr := mul_le_mul_of_nonneg_left (show b+H≤2*b by linarith) (sub_nonneg.mpr hhb)
      have hch : B*(T-B)≤b*(b-H) := by nlinarith only [hu,hl,hr]
      have hs := mul_le_mul_of_nonneg_left hch hνS
      have ht := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hhb)
      have hh : B*(ν*S*(T-B))≤B*(A*(b-H)) := by nlinarith only [hs,ht]
      have hf := le_of_mul_le_mul_left hh hB
      linarith only [hf,hW1]
  · have hbh : b≤H := (lt_of_not_ge hhb).le
    have hT' : T≤B := by
      by_contra! h
      have h1 := mul_pos (sub_pos.mpr h) (show 0<T+B by linarith)
      have h2 := mul_nonneg (sub_nonneg.mpr hbh) (show 0≤H+b by linarith)
      nlinarith only [h1,h2,hWEq,hW1,hBEq]
    have hshape := mul_le_mul_of_nonneg_left hT' hνS
    have hheight := mul_le_mul_of_nonneg_right hAr (sub_nonneg.mpr hbh)
    linarith only [hW2,hbEq,hshape,hheight]

theorem seven_mixed_lens_small_height {L W r A H S T ν : ℝ}
    (hA : 0≤A) (hA₁ : A≤1/50) (hH : 0≤H) (hH₁ : H≤655/1000)
    (hr : r^2≤3/7) (hL : L≤r^2) (hW : W≤r^2)
    (hS : 0≤S) (hS1 : S≤655/1000) (hT : 0≤T) (hT1 : T≤655/1000)
    (hν : 0≤ν) (hν1 : ν≤85/1000) :
    L+W+2*A*H+2*ν*S*T < 1 := by
  have hheight := mul_le_mul hA₁ hH₁ hH (by norm_num)
  have hangle := mul_le_mul (mul_le_mul hν1 hS1 hS (by norm_num)) hT1 hT (by norm_num)
  linarith only [hr,hL,hW,hheight,hangle]

#print axioms seven_mixed_lens_join
#print axioms seven_mixed_lens_small_height
end OSP.Borsuk
