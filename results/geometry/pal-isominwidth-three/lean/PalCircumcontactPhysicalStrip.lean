import PalCircumcontactActualSchur
import PalCircumcontactStripBracket

namespace OSP.PalCircumcontact
open Finset Matrix
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem actual_strip_G_bound (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (i : Fin 3) :
    (offShape p d (i+1))^2+(offShape p d (i+2))^2≤(deficitSum p d-pairDeficit p d i)^2/4 := by
  let a := pairDeficit p d
  let t := offShape p d
  let E := deficitSum p d
  have ha (j : Fin 3) : 0≤a j := add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
  have hT j : |t j|≤a j/2 := t_shape_abs p d hd hp j
  have hb j : (t j)^2≤(a j/2)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by have := ha j; positivity)).2 (hT j)
  have hsum : a (i+1)+a (i+2)=E-a i := by
    have hh := deficit_sum_groups p d
    change (∑ j,a j)=E at hh
    rw [Fin.sum_univ_three] at hh
    fin_cases i
    · change a 1+a 2=E-a 0; linarith only [hh]
    · change a 2+a 0=E-a 1; linarith only [hh]
    · change a 0+a 1=E-a 2; linarith only [hh]
  rw [show deficitSum p d-pairDeficit p d i=a (i+1)+a (i+2) from hsum.symm]
  change (t (i+1))^2+(t (i+2))^2≤(a (i+1)+a (i+2))^2/4
  nlinarith only [hb (i+1),hb (i+2),mul_nonneg (ha (i+1)) (ha (i+2))]

theorem dual_axis_norm (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (i : Fin 3) :
    ‖dualVector p d hM (axisUnit i)‖^2=gScale d*dualCoord p d hM (axisUnit i) i := by
  rw [form_dual_norm p d hd hM,inner_axisUnit]

theorem strip_scale_from_dual (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (i : Fin 3) :
    gScale d/‖dualVector p d hM (axisUnit i)‖ = (d/Real.sqrt 8)*Real.sqrt (reciprocalDual p d hM i) := by
  let D := ‖dualVector p d hM (axisUnit i)‖
  let h := reciprocalDual p d hM i
  let X := dualCoord p d hM (axisUnit i) i
  have hX : 0<X := reciprocalDual_pos p d hM i
  have hh : 0<h := by dsimp [h,reciprocalDual,X] at *; positivity
  have hD2 : D^2=gScale d*X := dual_axis_norm p d hd hM i
  have hSc : 0<gScale d := by unfold gScale; positivity
  have hD : 0<D := lt_of_le_of_ne (norm_nonneg _) (by
    intro h0; rw [←h0,zero_pow (by decide)] at hD2; exact (mul_pos hSc hX).ne' hD2.symm)
  have h8 : 0<Real.sqrt (8:ℝ) := by positivity
  change gScale d/D = (d/Real.sqrt 8)*Real.sqrt h
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤8),Real.sq_sqrt hh.le,hD2]
  change (gScale d)^2/(gScale d*X)=d^2/8*(1/X)
  have hs : gScale d=d^2/8 := rfl
  rw [←hs]
  field_simp

theorem actual_strip_near_distance (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hD : 23/20<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1)
    (hR : ∀ i,‖p i‖=R) (hbal : (∑ i,w i • p i)=0)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i : Fin 3) :
    (8/25:ℝ)<gScale d/‖dualVector p d hM (axisUnit i)‖*(1-|equilibriumCoord w i|) := by
  let E := deficitSum p d
  let a := pairDeficit p d i
  let v := equilibriumCoord w i
  let t := offShape p d
  let G := (t (i+1))^2+(t (i+2))^2
  let h := reciprocalDual p d hM i
  let δ := G/(1-E)
  have hn (j : Fin 3) : 0≤pairDeficit p d j :=
    add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
  have ha : a∈Set.Icc (0:ℝ) E := by
    refine ⟨hn i,?_⟩
    exact (single_le_sum (fun j _=>hn j) (mem_univ i)).trans_eq (deficit_sum_groups p d)
  have hL : 0<1-E := by dsimp [E]; have := hE.2; linarith
  have hδ : δ∈Set.Icc (0:ℝ) ((E-a)^2/(4*(1-E))) := by
    refine ⟨div_nonneg (by dsimp [G]; positivity) hL.le,?_⟩
    have h := div_le_div_of_nonneg_right (actual_strip_G_bound p d hd hp i) hL.le
    change (G/(1-E))≤(E-a)^2/(4*(1-E))
    exact h.trans_eq (by change (E-a)^2/4/(1-E)=_; field_simp)
  obtain ⟨h1,h2,h3⟩ := actual_schur_columns p d R hd hp w hw hR hbal hM hE i
  have hδ1 : 1+a-E/2-δ≤h := h1
  have hδ2 : h*|v|≤a/2+δ := h3.trans (add_le_add_left (t_shape_abs p d hd hp i) δ)
  rw [strip_scale_from_dual p d hd hM]
  exact strip_halfdistance E a δ h v d hE ha hδ hδ1 hδ2 hD

theorem inball_inside_open_strips (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hD : 23/20<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1)
    (hR : ∀ i,‖p i‖=R) (hbal : (∑ i,w i • p i)=0)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (r : ℝ) (hr : r≤8/25) (y : Fin 3→ℝ) (hy : axisPoint p y∈Metric.closedBall 0 r) (i : Fin 3) : |y i|<1 := by
  let D := dualVector p d hM (axisUnit i)
  let v := equilibriumCoord w i
  have hs : 0<gScale d := by unfold gScale; positivity
  have hD2 : ‖D‖^2=gScale d*dualCoord p d hM (axisUnit i) i := dual_axis_norm p d hd hM i
  have hd' : 0<‖D‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro hd0
    rw [←hd0,zero_pow (by decide)] at hD2
    exact (mul_pos hs (reciprocalDual_pos p d hM i)).ne' hD2.symm
  have H : r<gScale d/‖D‖*(1-|v|) :=
    hr.trans_lt (actual_strip_near_distance p d R hd hD hp w hw hR hbal hM hE i)
  have hcoeff := point_inner_dual p d hd hM w hw hbal y (axisUnit i)
  change ⟪D,axisPoint p y⟫_ℝ=gScale d*inner3 (y-equilibriumCoord w) (axisUnit i) at hcoeff
  rw [inner_axisUnit] at hcoeff
  have hAbb := abs_real_inner_le_norm D (axisPoint p y)
  rw [hcoeff,abs_mul,abs_of_pos hs] at hAbb
  change gScale d*|y i-v|≤‖D‖*‖axisPoint p y‖ at hAbb
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  have hu := hAbb.trans (mul_le_mul_of_nonneg_left hy hd'.le)
  have HH : r*‖D‖<gScale d*(1-|v|) := by
    have HH := (lt_div_iff₀ hd').1 (show r<gScale d*(1-|v|)/‖D‖ by rwa [mul_div_right_comm])
    exact HH
  have H1 : |y i-v|<1-|v| := by
    apply lt_of_mul_lt_mul_left _ hs.le
    exact hu.trans_lt (by simpa only [mul_comm] using HH)
  have htri : |y i|≤|y i-v|+|v| := by
    simpa only [sub_add_cancel] using abs_add_le (y i-v) v
  linarith only [H1,htri]

#print axioms inball_inside_open_strips
end
end OSP.PalCircumcontact
