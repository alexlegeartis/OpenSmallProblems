import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OSP.PalCircumcontact
open Finset
open scoped BigOperators

def posPart (x : ℝ) : ℝ := max 0 x

theorem weighted_sq_bound {ι : Type*} (I : Finset ι) (a y : ι→ℝ) (ha : ∀ i∈I,0≤a i)
    (hS : 0<∑ i∈I,a i) :
    (∑ i∈I,a i*y i)^2≤(∑ i∈I,a i)*(∑ i∈I,a i*(y i)^2) := by
  let S := ∑ i∈I,a i
  let Y := ∑ i∈I,a i*y i
  have hh : 0≤∑ i∈I,a i*(y i-Y/S)^2 :=
    sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  have he : (∑ i∈I,a i*(y i-Y/S)^2)=(∑ i∈I,a i*(y i)^2)-Y^2/S := by
    calc
      _ = ∑ i∈I,(a i*(y i)^2-2*(Y/S)*(a i*y i)+(Y/S)^2*a i) := by
        apply sum_congr rfl; intro i hi; ring
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,←mul_sum]
        change (∑i∈I,a i*(y i)^2)-2*(Y/S)*Y+(Y/S)^2*S=_
        field_simp
        ring
  rw [he,sub_nonneg] at hh
  exact (div_le_iff₀ hS).1 hh |>.trans_eq (mul_comm _ _)

theorem grouped_face_square {ι : Type*} (I : Finset ι) (a q : ι→ℝ) (r A b : ℝ)
    (ha : ∀ i∈I,0≤a i ∧ a i≤A) (hS : 0<∑ i∈I,a i) (hB : (∑i∈I,a i*q i)≤b) :
    (∑i∈I,a i)*(posPart (r-b/(∑i∈I,a i)))^2 ≤ A*(∑i∈I,(posPart (r-q i))^2) := by
  let S := ∑i∈I,a i
  let y := fun i => posPart (r-q i)
  let Y := ∑i∈I,a i*y i
  have hS0 : 0<S := hS
  have hy (i : ι) : 0≤y i := le_max_left _ _
  have hYn : 0≤Y := sum_nonneg fun i hi => mul_nonneg (ha i hi).1 (hy i)
  have hy' (i : ι) : r-q i≤y i := le_max_right _ _
  have hrb : S*r-b≤Y := by
    have hh : (∑i∈I,a i*(r-q i))≤Y :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy' i) (ha i hi).1
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at hh
    change S*r-(∑ i∈I,a i*q i)≤Y at hh
    linarith only [hh,hB]
  let X := posPart (r-b/S)
  have hXn : 0≤X := le_max_left _ _
  have hXY : S*X≤Y := by
    dsimp [X,posPart]
    rw [mul_max_of_nonneg _ _ hS0.le,mul_zero]
    apply max_le hYn
    have he : S*(r-b/S)=S*r-b := by field_simp
    rwa [he]
  have hsq := (sq_le_sq₀ (mul_nonneg hS0.le hXn) hYn).2 hXY
  have hw := weighted_sq_bound I a y (fun i hi => (ha i hi).1) hS
  have hsum : (∑i∈I,a i*(y i)^2)≤A*(∑i∈I,(y i)^2) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (ha i hi).2 (sq_nonneg _)
  apply le_of_mul_le_mul_left ?_ hS0
  calc
    S*(S*X^2) = (S*X)^2 := by ring
    _ ≤ Y^2 := hsq
    _ ≤ S*(∑i∈I,a i*(y i)^2) := hw
    _ ≤ S*(A*(∑i∈I,(y i)^2)) := mul_le_mul_of_nonneg_left hsum hS0.le

theorem positiveSquare_jensen (x y a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    posPart (a*x+b*y)^2≤a*(posPart x)^2+b*(posPart y)^2 := by
  have hx0 : 0≤posPart x := le_max_left _ _
  have hy0 : 0≤posPart y := le_max_left _ _
  have hz0 : 0≤posPart (a*x+b*y) := le_max_left _ _
  have hm : posPart (a*x+b*y)≤a*posPart x+b*posPart y := by
    apply max_le (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 y) hb)
  apply ((sq_le_sq₀ hz0 (hz0.trans hm)).2 hm).trans
  have hE : a*(posPart x)^2+b*(posPart y)^2-(a*posPart x+b*posPart y)^2 =
      a*b*(posPart x-posPart y)^2 := by
    linear_combination -(a*(posPart x)^2+b*(posPart y)^2)*(hab)
  rw [←sub_nonneg,hE]
  positivity

noncomputable def splitFaceSq (a b r c w : ℝ) :=
  a*posPart (r-c*w/a)^2+b*posPart (r-c*(1-w)/b)^2

theorem splitFaceSq_jensen (a b r c x y s t : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : 0≤s) (ht : 0≤t) (hst : s+t=1) :
    splitFaceSq a b r c (s*x+t*y)≤s*splitFaceSq a b r c x+t*splitFaceSq a b r c y := by
  unfold splitFaceSq
  have he1 : r-c*(s*x+t*y)/a=s*(r-c*x/a)+t*(r-c*y/a) := by
    linear_combination -r*hst
  have he2 : r-c*(1-(s*x+t*y))/b=s*(r-c*(1-x)/b)+t*(r-c*(1-y)/b) := by
    linear_combination (c/b-r)*hst
  rw [he1,he2]
  have h1 := mul_le_mul_of_nonneg_left (positiveSquare_jensen (r-c*x/a) (r-c*y/a) s t hs ht hst) ha
  have h2 := mul_le_mul_of_nonneg_left (positiveSquare_jensen (r-c*(1-x)/b) (r-c*(1-y)/b) s t hs ht hst) hb
  nlinarith only [h1,h2]

theorem splitFaceSq_minimizer (a b r c w : ℝ) (ha : 0<a) (hb : 0<b) :
    splitFaceSq a b r c (a/(a+b))≤splitFaceSq a b r c w := by
  have hab : 0<a+b := by positivity
  let s := a/(a+b)
  let t := b/(a+b)
  have hs : 0≤s := by dsimp [s]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  have hst : s+t=1 := by dsimp [s,t]; field_simp
  have h1 : r-c*s/a=r-c/(a+b) := by dsimp [s]; field_simp
  have h2 : r-c*(1-s)/b=r-c/(a+b) := by dsimp [s]; field_simp; ring
  have h3 : s*(r-c*w/a)+t*(r-c*(1-w)/b)=r-c/(a+b) := by
    dsimp [s,t]; field_simp; ring
  have hh := positiveSquare_jensen (r-c*w/a) (r-c*(1-w)/b) s t hs ht hst
  rw [h3] at hh
  have H := mul_le_mul_of_nonneg_left hh hab.le
  unfold splitFaceSq
  change a*posPart (r-c*s/a)^2+b*posPart (r-c*(1-s)/b)^2≤_
  rw [h1,h2]
  dsimp [s,t] at H
  have he : ∀ X Y : ℝ, (a+b)*(a/(a+b)*X+b/(a+b)*Y)=a*X+b*Y := by
    intro X Y
    field_simp
  rw [he] at H
  nlinarith only [H]

theorem splitFaceSq_truncated_min (a b r c w U : ℝ) (ha : 0<a) (hb : 0<b) (hw : w≤U) :
    splitFaceSq a b r c (min (a/(a+b)) U) ≤ splitFaceSq a b r c w := by
  let z := a/(a+b)
  by_cases h : z≤U
  · rw [min_eq_left h]
    exact splitFaceSq_minimizer a b r c w ha hb
  · have hzU : U<z := lt_of_not_ge h
    rw [min_eq_right hzU.le]
    let t := (U-w)/(z-w)
    let s := 1-t
    have hzw : 0<z-w := sub_pos.mpr (hw.trans_lt hzU)
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hw) hzw.le
    have hs : 0≤s := sub_nonneg.mpr ((div_le_one hzw).2 (by linarith only [hzU]))
    have he : s*w+t*z=U := by
      dsimp [s,t]
      field_simp
      ring
    have hh := splitFaceSq_jensen a b r c w z s t ha.le hb.le hs ht (by dsimp [s]; ring)
    rw [he] at hh
    have hm := splitFaceSq_minimizer a b r c w ha hb
    have hmul := mul_le_mul_of_nonneg_left hm ht
    dsimp [s] at hh
    nlinarith only [hh,hmul]

#print axioms splitFaceSq_truncated_min
#print axioms grouped_face_square
end OSP.PalCircumcontact
