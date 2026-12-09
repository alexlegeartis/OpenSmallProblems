import BorsukSevenThinSelector
import BorsukSevenReduceToThin

open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowRLo rowH seven_reduce_to_thin box_b_nonneg_le)

theorem seven_eight_thin_thick : BorsukSevenEightThinThick := by
  intro A r p w hdiam hball hlo hhi hp ha hw hW hc
  apply seven_reduce_to_thin hdiam hball hlo hhi hp ha hw hW hc
  intro b w' σ hb hw' hmax i hri hRi h n hh hn hinj hcoord hsmall hP
  have hwpos (j : Fin 8) : 0<w' j := by rw [hw']; exact hw _
  have hbmem (j : Fin 8) : b j ∈ A := by rw [hb]; exact (hp _).1
  have hbnorm (j : Fin 8) : ‖b j‖=r := by rw [hb]; exact (hp _).2
  have hr : (651/1000:ℝ)≤r := by
    have hs : (651/1000:ℝ)≤seamR := by norm_num [seamR]
    exact hs.trans hlo.le
  have hrp : 0<r := by linarith only [hr]
  have hH : (rowH i:ℝ)<r := by
    have hsmallH : (rowH i:ℝ)<651/1000 := by
      fin_cases i <;> norm_num [rowH,Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact hsmallH.trans_le hr
  obtain ⟨j,τ,R,u,hj,hjH,hRp,hRr,hnj,hu,hum,huW,huc,hpts,hper,hInd⟩ :=
    seven_thin_nearest_chart b w' h n hwpos hh hn hinj hcoord hsmall hH hbnorm
  let q (k : Fin 7) := b (j.succAbove (τ k))-h j • n j
  let e : E7 := r⁻¹ • (q 0+h j • n j)
  let f : E7 := thinAxis q (n j) r R (h j)
  have heq (k : Fin 7) : h j • n j+q k=b (j.succAbove (τ k)) := by dsimp [q]; abel
  obtain ⟨he,hf,hef⟩ := thin_axis_ready q (n j) hrp hRp hRr hnj (hpts 0) (hper 0)
  have hBall (x : A) : ‖x.1‖≤r := (sq_le_sq₀ (norm_nonneg _) hrp.le).mp (hball _ x.2)
  have hD (x : A) (k : Fin 7) : ‖x.1-(h j • n j+q k)‖^2≤1 := by
    rw [heq]
    exact hdiam _ x.2 _ (hbmem _)
  have hQP (k l : Fin 7) : ‖q k-q l‖^2≤1 := by
    dsimp [q]
    rw [sub_sub_sub_cancel_right]
    exact hdiam _ (hbmem _) _ (hbmem _)
  have hpole : q 0+h j • n j=r • e := by dsimp [e]; rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
  have hLens (x : A) : ‖x.1‖^2≤1-r^2+2*r*⟪e,x.1⟫ := by
    have hd := hD x 0
    rw [show h j • n j+q 0 = r • e by rw [add_comm,hpole],norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hrp,he,mul_one,
      real_inner_smul_right] at hd
    rw [← real_inner_comm x.1 e] at hd
    linarith only [hd]
  obtain ⟨hb0,hb1⟩ := box_b_nonneg_le hr hhi.le
  let B := Real.sqrt (r^2-(1/(2*r)-r)^2)
  have hBpre : 0≤r^2-(1/(2*r)-r)^2 := by
    have hb2 := (sq_le_sq₀ hb0 hrp.le).2 (hb1.trans (by linarith only [hr]))
    linarith only [hb2]
  have hB : B^2=r^2-(1/(2*r)-r)^2 := Real.sq_sqrt hBpre
  apply seven_thin_selector (fun x : A => x.1) e f he hf hef i hr hRi hB (Real.sqrt_nonneg _)
    hBall hLens
  intro x hx hu' hv
  exact thin_unsafe_actual_point i q (n j) x.1 u hrp hri hRi hRp hj.le hjH.le hRr
    (Real.sqrt_nonneg _) hB hnj hper hu huW huc hum hInd hpts hQP (hBall x) (hD x) hx hu' (by simpa only [B,e,mul_comm,mul_left_comm,mul_assoc] using hv)

theorem borsuk_seven_upper_forty_four :
    ∀ {A : Set E7}, (∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1) →
      StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 :=
  borsuk_seven_of_eight_thin_thick seven_eight_thin_thick

#print axioms seven_eight_thin_thick
#print axioms borsuk_seven_upper_forty_four
end OSP.Borsuk.ThinCertificate
