import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

namespace OSP.PalCircumcontact
noncomputable section

theorem frustum_bonus_algebra (A H r B C : ℝ) (hA : 0<A) (hH : 0≤H) (hr : 0≤r)
    (hx : (19*r/2)*H/A≤4) (hB : (19*r/2)*H/3≤B)
    (hC : (3/5)*(19*r/2)*((19*r/2)*H^2/(9*A))≤C) :
    A*H/3+19*r/27*H^2 ≤
      (H-(19*r/2)*H^2/(9*A))*(A+B+C)/3 := by
  let g := 19*r/2
  let x := g*H/A
  let e := g*H^2/(9*A)
  change x≤4 at hx
  change g*H/3≤B at hB
  change (3/5)*g*e≤C at hC
  have hx0 : 0≤x := by dsimp [x,g]; positivity
  have he : e=x*H/9 := by dsimp [e,x]; field_simp
  have heH : e≤H := by rw [he]; nlinarith only [hH,mul_nonneg (sub_nonneg.mpr hx) hH]
  have hBC : A+g*H/3+(3/5)*g*e≤A+B+C := by linarith only [hB,hC]
  have ht := mul_le_mul_of_nonneg_left hBC (sub_nonneg.mpr heH)
  have hh : (H-e)*(A+g*H/3+(3/5)*g*e)/3-A*H/3-(2/27)*g*H^2 =
      g*H^2*x*(4-x)/405 := by
    dsimp [e,x]
    field_simp
    ring
  have hg : 0≤g := by dsimp [g]; positivity
  have h4 : 0≤4-x := sub_nonneg.mpr hx
  have hP : 0≤g*H^2*x*(4-x)/405 := by positivity
  have hc : 19*r/27=(2/27)*g := by dsimp [g]; ring
  rw [hc]
  change A*H/3+(2/27)*g*H^2≤(H-e)*(A+B+C)/3
  nlinarith only [ht,hh,hP]

theorem frustum_face_bonus (A P H r : ℝ) (hA : 47/100<A) (hP : 0≤P)
    (hH : 0<H) (hH' : H≤103/500) (hr : 0<r) (hr' : r≤37/125)
    (hPer : 3*Real.sqrt 3*A≤(P/2)^2) :
    let e := (19*r/2)*H^2/(9*A)
    let b := Real.sqrt (e*(2*r-e))
    0<H-e ∧ 0≤e ∧ A*H/3+19*r/27*H^2≤(H-e)*(A+P*b/2+Real.pi*b^2)/3 := by
  dsimp
  let g := 19*r/2
  let e := g*H^2/(9*A)
  let b := Real.sqrt (e*(2*r-e))
  have hg : 0<g := by dsimp [g]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  have hb : 0≤b := Real.sqrt_nonneg _
  have hAn : 0<A := by linarith
  have hx : g*H/A≤4 := by
    apply (div_le_iff₀ hAn).2
    have h := mul_le_mul hr' hH' hH.le (by norm_num : (0:ℝ)≤37/125)
    dsimp [g]
    norm_num at h
    nlinarith only [h,hA]
  have heH : e<H := by
    have heq : e=(g*H/A)*H/9 := by dsimp [e]; field_simp
    rw [heq]
    nlinarith only [hH,mul_le_mul_of_nonneg_right hx hH.le]
  have he10 : e≤r/10 := by
    dsimp [e]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<9*A)).2
    have hSq := (sq_le_sq₀ hH.le (by norm_num : (0:ℝ)≤103/500)).2 hH'
    have h := mul_le_mul_of_nonneg_left hSq hr.le
    dsimp [g]
    nlinarith only [h,hr,mul_le_mul_of_nonneg_left hA.le hr.le]
  have hB2 : b^2=e*(2*r-e) := Real.sq_sqrt (by positivity [show 0≤2*r-e by linarith])
  let S := Real.sqrt (3:ℝ)
  have hS : 0≤S := Real.sqrt_nonneg _
  have hS1 : 5/3≤S := (Real.le_sqrt (by norm_num : (0:ℝ)≤5/3) (by norm_num : (0:ℝ)≤3)).2 (by norm_num)
  have ha' : g≤3*S*(2*r-e) := by
    have h := mul_le_mul_of_nonneg_right hS1 (show 0≤2*r-e by linarith)
    dsimp [g]
    nlinarith only [h,he10]
  have hP' : g*H/3≤P*b/2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have h1 := mul_le_mul_of_nonneg_right hPer (sq_nonneg b)
    change 3*S*A*b^2≤(P/2)^2*b^2 at h1
    have h2 := mul_le_mul_of_nonneg_left ha' (show 0≤A*e by positivity)
    have h2' : A*e*g ≤ 3*S*A*b^2 := by rw [hB2]; nlinarith only [h2]
    have foo : A*e*g=(g*H/3)^2 := by dsimp [e]; field_simp; ring
    nlinarith only [h1,h2',foo]
  have hC' : (3/5)*g*e≤Real.pi*b^2 := by
    have hSu : S≤26/15 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have hπ := Real.pi_gt_d2
    have h := mul_le_mul_of_nonneg_right (show (3/5)*3*S≤Real.pi by linarith only [hSu,hπ])
          (show 0≤e*(2*r-e) by positivity [show 0≤2*r-e by linarith])
    have h' := mul_le_mul_of_nonneg_left ha' (show 0≤(3/5)*e by positivity)
    rw [hB2]
    nlinarith only [h,h']
  exact ⟨sub_pos.mpr heH,he,frustum_bonus_algebra A H r (P*b/2) (Real.pi*b^2)
    hAn hH.le hr.le hx hP' hC'⟩

#print axioms frustum_face_bonus
#print axioms frustum_bonus_algebra
end
end OSP.PalCircumcontact
