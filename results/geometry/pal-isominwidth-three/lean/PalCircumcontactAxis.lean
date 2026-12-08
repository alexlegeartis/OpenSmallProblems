import PalCircumcontactShape

namespace OSP.PalCircumcontact
open Finset Set MeasureTheory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

def axesLinear (p : Fin 4→Space) : (Fin 3→ℝ) →ₗ[ℝ] Space where
  toFun y := ∑ i,y i • affineAxis p i
  map_add' x y := by simp only [Pi.add_apply, add_smul,Finset.sum_add_distrib]
  map_smul' r y := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem axesLinear_norm_sq (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (y : Fin 3→ℝ) :
    ‖axesLinear p y‖^2=gScale d*form3 (gramShape p d) y := by
  rw [←real_inner_self_eq_norm_sq]
  change ⟪(∑ i,y i • affineAxis p i),(∑ i,y i • affineAxis p i)⟫_ℝ=_
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,form3,gramShape,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  have hg : gScale d ≠ 0 := by unfold gScale; positivity
  field_simp
  rw [real_inner_comm (affineAxis p i) (affineAxis p j)]

theorem normSq3_pos {y : Fin 3→ℝ} (hy : y≠0) : 0<normSq3 y := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, y i≠0 := by
    by_contra! h
    exact hy (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ i))

theorem axesLinear_bijective (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hE : deficitSum p d<1) :
    Function.Bijective (axesLinear p) := by
  have hI : Function.Injective (axesLinear p) := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro y hy
    by_contra hn
    have hquad : 0<form3 (gramShape p d) y := by
      rw [gram_eq_shapeModel p d hd,form3_shape]
      apply (mul_pos (sub_pos.mpr hE) (normSq3_pos hn)).trans_le
      apply (quadratic_shape_bounds _ _ _ _ ?_ (deficit_sum_groups p d) (t_shape_abs p d hd hp)).1
      exact fun i => add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
    have hs : 0<gScale d := by unfold gScale; positivity
    have hmass := axesLinear_norm_sq p d hd y
    rw [hy,norm_zero,zero_pow (by decide)] at hmass
    exact (mul_pos hs hquad).ne' hmass.symm
  exact ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hI⟩

def axisPoint (p : Fin 4→Space) (y : Fin 3→ℝ) : Space := affineCenter p+axesLinear p y

theorem axisPoint_vertex (p : Fin 4→Space) (i : Fin 4) : axisPoint p (refSign i) = p i :=
  (affineParity_repr p i).symm

theorem axisPoint_ball (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hR0 : 0≤R) (w : Fin 4→ℝ)
    (hR : ∀ i,‖p i‖=R) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) (y : Fin 3→ℝ) :
    axisPoint p y ∈ Metric.closedBall 0 R ↔
      form3 (gramShape p d) y-2*inner3 y (offShape p d)≤3-deficitSum p d/2 := by
  let v := equilibriumCoord w
  let M := gramShape p d
  have he : axisPoint p y = -(axesLinear p (v-y)) := by
    rw [map_sub,neg_sub,axisPoint,balance_axis_coords p w hw hbal,sub_eq_add_neg,add_comm]
    rfl
  have hm : act3 M v=offShape p d := contact_action p d R hd w hR hw hbal
  have hnorm := axesLinear_norm_sq p d hd (v-y)
  rw [form3_sub M v y (gramShape_symm p d),hm] at hnorm
  have hr := xi_form_identity p d R hd w hR hw hbal
  change 3-8*R^2/d^2=deficitSum p d/2-form3 M v at hr
  have hs : 0<gScale d := by unfold gScale; positivity
  have hrEq : R^2=gScale d*(3-deficitSum p d/2+form3 M v) := by
    have hr' : 8*R^2/d^2=3-deficitSum p d/2+form3 M v := by linarith only [hr]
    have H := (div_eq_iff (show d^2≠0 by positivity)).1 hr'
    unfold gScale
    linarith only [H,show (3-deficitSum p d/2+form3 M v)*d^2=d^2*(3-deficitSum p d/2+form3 M v) by ring]
  rw [Metric.mem_closedBall,dist_zero_right,he,norm_neg,←sq_le_sq₀ (norm_nonneg _) hR0,hnorm,hrEq]
  rw [mul_le_mul_iff_of_pos_left hs]
  change form3 M v+form3 M y-2*inner3 y (offShape p d)≤_ ↔ form3 M y-2*inner3 y (offShape p d)≤_
  constructor <;> intro h <;> linarith only [h]

#print axioms axisPoint_ball
#print axioms axesLinear_bijective
end
end OSP.PalCircumcontact
