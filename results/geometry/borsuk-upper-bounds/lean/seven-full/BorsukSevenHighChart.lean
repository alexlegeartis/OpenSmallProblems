import BorsukSevenMiddleAssembly
import BorsukEightNoUnsafe
open scoped BigOperators
namespace OSP.Borsuk

structure SevenHighChart (X : Type) where
  r : ℝ
  b : ℝ
  B : ℝ
  az : X → Fin 6 → ℝ
  height : X → ℝ
  minR : 6576/10000≤r
  maxR : r^2≤7/16
  b0 : 0≤b
  b1 : b≤103/1000
  B0 : 649/1000<B
  bEq : 2*r*b=1-2*r^2
  BEq : B^2+b^2=r^2
  ball : ∀ x, energy (az x)+(height x)^2≤r^2
  lens : ∀ x, energy (az x)+(height x)^2 ≤ 1-r^2+2*r*height x

namespace SevenHighChart
variable {X : Type} (C : SevenHighChart X)

noncomputable def horiz (x : X) : ℝ := Real.sqrt (energy (C.az x))

noncomputable def radial (x : X) : ℝ := energy (C.az x)+(C.height x)^2

noncomputable def dist (x y : X) : ℝ := sqDistance (C.az x) (C.az y)+(C.height x-C.height y)^2

noncomputable def upperF (ν : ℝ) (x : X) : ℝ :=
  C.radial x+C.r^2+2*C.height x*C.b+2*ν*C.horiz x*C.B

theorem horiz_nonneg (x : X) : 0≤C.horiz x := Real.sqrt_nonneg _

theorem horiz_energy (x : X) : energy (C.az x)=(C.horiz x)^2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

theorem rad_eq (x : X) : (C.horiz x)^2+(C.height x)^2=C.radial x := by
  rw [← C.horiz_energy]; rfl

theorem hpos_le_r {x : X} (h : 0≤C.height x) : C.height x≤C.r := by
  have hr : 0≤C.r := by linarith only [C.minR]
  have hb := C.ball x
  have he : 0≤energy (C.az x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [hr,h,hb,he]

theorem dist_comm (x y : X) : C.dist x y=C.dist y x := by
  have hs : sqDistance (C.az x) (C.az y)=sqDistance (C.az y) (C.az x) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold dist
  rw [hs]
  ring

theorem small_horiz (x : X) : C.horiz x≤662/1000 := by
  have hh := C.horiz_energy x
  have hr := C.ball x
  have hsq : (C.horiz x)^2 ≤ (662/1000:ℝ)^2 := by
    nlinarith only [hh,hr,C.maxR,sq_nonneg (C.height x)]
  exact (sq_le_sq₀ (C.horiz_nonneg x) (by norm_num)).1 hsq

theorem radial_le (x : X) : C.radial x≤C.r^2 := C.ball x

theorem same_pair {x y : X} (hprod : 0≤C.height x*C.height y)
    (hd : -((85/1000)*C.horiz x*C.horiz y)≤coordinatesDot (C.az x) (C.az y)) :
    C.dist x y≤sevenMidQ := by
  unfold dist
  apply seven_pair_uniform_of_dot (C.horiz_energy x) (C.horiz_energy y) (C.rad_eq x) (C.rad_eq y) hd
  have hb : (85/1000)*C.horiz x*C.horiz y ≤ (85/1000:ℝ)*(662/1000)^2 := by
    have h := mul_le_mul (C.small_horiz x) (C.small_horiz y) (C.horiz_nonneg y) (by norm_num)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤85/1000 by norm_num)
    nlinarith only [h']
  unfold sevenMidQ
  linarith only [C.radial_le x,C.radial_le y,C.maxR,hprod,hb]

theorem mixed_pair {x y : X} (hx : 0≤C.height x) (hy : C.height y≤0)
    (hf : C.upperF (85/1000) x≤sevenMidQ)
    (hd : -((85/1000)*C.horiz x*C.horiz y)≤coordinatesDot (C.az x) (C.az y)) :
    C.dist x y≤sevenMidQ := by
  let A := C.height x
  let H := -C.height y
  let S := C.horiz x
  let T := C.horiz y
  let L := C.radial x
  let W := C.radial y
  have hw : T^2+H^2=W := by dsimp [H,T,W]; rw [neg_sq,C.rad_eq]
  have hW := C.radial_le y
  have hW2 : W≤1-C.r^2-2*C.r*H := by dsimp [W,H,radial]; linarith only [C.lens y]
  have hH : 0≤H := neg_nonneg.mpr hy
  have hAr : A≤C.r := C.hpos_le_r hx
  have hS := C.horiz_nonneg x
  have hT := C.horiz_nonneg y
  unfold dist
  apply seven_pair_uniform_of_dot (C.horiz_energy x) (C.horiz_energy y) (C.rad_eq x) (C.rad_eq y) hd
  change L+W-2*A*C.height y+2*(85/1000)*S*T≤sevenMidQ
  have hHneg : C.height y = -H := by simp [H]
  rw [hHneg]
  by_cases ha : 1/50≤A
  · have hleft : (85/1000)*S*C.b ≤ (85/1000:ℝ)*(662/1000)*(103/1000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (C.small_horiz x) (by norm_num)) C.b1 C.b0 (by norm_num)
    have hright : (1/50)*(649/1000) ≤ A*C.B :=
      mul_le_mul ha C.B0.le (by norm_num) hx
    have hslope : (85/1000)*S*C.b≤A*C.B := hleft.trans ((by norm_num : (85/1000:ℝ)*(662/1000)*(103/1000)≤(1/50)*(649/1000)).trans hright)
    have hh := seven_mixed_lens_join (L:=L) hx hAr hH C.b0 (by linarith only [C.B0])
      hS hT (by norm_num) C.bEq C.BEq hw hW hW2 hslope
    change L+C.r^2+2*A*C.b+2*(85/1000)*S*C.B≤sevenMidQ at hf
    linarith only [hh,hf]
  · have hsmall : W+2*A*H≤C.r^2+2*A*C.b := by
      by_cases hb : H≤C.b
      · have h := mul_le_mul_of_nonneg_left hb hx
        linarith only [h,hW]
      · have h := mul_le_mul_of_nonneg_right hAr (sub_nonneg.mpr (le_of_not_ge hb))
        nlinarith only [h,hW2,C.bEq]
    have hsmall2 : A*C.b≤(1/50:ℝ)*(103/1000) :=
      mul_le_mul (le_of_not_ge ha) C.b1 C.b0 (by norm_num)
    have hxT : (85/1000)*S*T≤(85/1000:ℝ)*(662/1000)^2 := by
      have h := mul_le_mul (C.small_horiz x) (C.small_horiz y) hT (by norm_num)
      have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤85/1000 by norm_num)
      nlinarith only [h']
    unfold sevenMidQ
    linarith only [hsmall,hsmall2,hxT,C.radial_le x,C.maxR]

theorem cap_pair {x y : X} (hx : 4331/10000≤C.height x) (hy : 4331/10000≤C.height y) :
    C.dist x y ≤ sevenMidQ := by
  let U : ℝ := 4331/10000
  let a := C.height x
  let b := C.height y
  have hA : energy (C.az x)+(a-U)^2≤C.r^2-U^2 := by
    have h : 0≤U*(a-U) := mul_nonneg (show 0≤U by norm_num [U]) (sub_nonneg.mpr hx)
    have hc : energy (C.az x)+a^2≤C.r^2 := C.ball x
    nlinarith only [h,hc]
  have hB : energy (C.az y)+(b-U)^2≤C.r^2-U^2 := by
    have h : 0≤U*(b-U) := mul_nonneg (show 0≤U by norm_num [U]) (sub_nonneg.mpr hy)
    have hc : energy (C.az y)+b^2≤C.r^2 := C.ball y
    nlinarith only [h,hc]
  have ht : 0≤energy (fun j => C.az x j+C.az y j) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : energy (fun j => C.az x j+C.az y j) =
      energy (C.az x)+energy (C.az y)+2*coordinatesDot (C.az x) (C.az y) := by
    unfold energy coordinatesDot
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [heq] at ht
  unfold dist sevenMidQ
  rw [sqDistance_split]
  norm_num [U] at hA hB
  have hsq := sq_nonneg (a+b-2*U)
  norm_num [U] at hsq
  change energy (C.az x)+energy (C.az y)-2*coordinatesDot (C.az x) (C.az y)+(a-b)^2≤_
  nlinarith only [hA,hB,C.maxR,ht,hsq]

end SevenHighChart
end OSP.Borsuk
