import PalCircumcontactActualCross

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

def closedStrips (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) : Set Space :=
  {x | ∀ i : Fin 3, |⟪dualVector p d hM (axisUnit i),x⟫_ℝ/gScale d+equilibriumCoord w i|≤1}

theorem strips_closed (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) :
    IsClosed (closedStrips p d hM w) := by
  have H : closedStrips p d hM w =
      ⋂ i : Fin 3, {x : Space | |⟪dualVector p d hM (axisUnit i),x⟫_ℝ/gScale d+equilibriumCoord w i|≤1} := by
    ext x
    simp [closedStrips]
  rw [H]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem strips_convex (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) :
    Convex ℝ (closedStrips p d hM w) := by
  intro x hx y hy a b ha hb hab i
  let u := dualVector p d hM (axisUnit i)
  let v := equilibriumCoord w i
  change |⟪u,a • x+b • y⟫_ℝ/gScale d+v|≤1
  have h : ⟪u,a • x+b • y⟫_ℝ/gScale d+v =
      a*(⟪u,x⟫_ℝ/gScale d+v)+b*(⟪u,y⟫_ℝ/gScale d+v) := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linear_combination -v*hab
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  have h1 := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 := mul_le_mul_of_nonneg_left (hy i) hb
  change a*|⟪u,x⟫_ℝ/gScale d+v|≤a*1 at h1
  change b*|⟪u,y⟫_ℝ/gScale d+v|≤b*1 at h2
  linarith only [h1,h2,hab]

theorem axisPoint_strips (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hM : gramSolid p d) (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (y : Fin 3→ℝ) :
    axisPoint p y∈closedStrips p d hM w ↔ ∀ i, |y i|≤1 := by
  have H (i : Fin 3) : ⟪dualVector p d hM (axisUnit i),axisPoint p y⟫_ℝ/gScale d+equilibriumCoord w i=y i := by
    rw [point_inner_dual p d hd hM w hw hbal,inner_axisUnit,mul_div_cancel_left₀]
    · exact sub_add_cancel _ _
    · unfold gScale; positivity
  change (∀ i, |⟪dualVector p d hM (axisUnit i),axisPoint p y⟫_ℝ/gScale d+equilibriumCoord w i|≤1) ↔ _
  simp_rw [H]

theorem tetra_inside_strips (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hM : gramSolid p d) (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0) :
    tetraOf p ⊆ closedStrips p d hM w := by
  apply convexHull_min _ (strips_convex p d hM w)
  rintro _ ⟨i,rfl⟩
  rw [←axisPoint_vertex p i,axisPoint_strips p d hd hM w hw hbal]
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [refSign,Matrix.cons_val_two]

theorem actual_inball_strips (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hD : 23/20<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1)
    (hR : ∀ i,‖p i‖=R) (hbal : (∑ i,w i • p i)=0)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (r : ℝ) (hr : r≤8/25) : Metric.closedBall 0 r ⊆ closedStrips p d hM w := by
  intro x hx
  obtain ⟨y,rfl⟩ := axisPoint_surjective p d hd hp (hE.2.trans_lt (by norm_num)) x
  rw [axisPoint_strips p d hd hM w hw hbal]
  intro i
  exact (inball_inside_open_strips p d R hd hD hp w hw hR hbal hM hE r hr y hx i).le

theorem tetra_face_inside (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (x : Space) (hx : x∈tetraOf p) (i : Fin 4) :
    ⟪faceUnit p d hM i,x⟫_ℝ≤faceHeight p d hM w i := by
  have hE1 := hE.2.trans_lt (by norm_num : (39/100:ℝ)<1)
  obtain ⟨y,rfl⟩ := axisPoint_surjective p d hd hp hE1 x
  have hh := (axis_tetra_iff p d hd hp hE1 y).1 hx
  have H := faceUnit_inner_subheight p d hd hM w hw hbal i y
  apply sub_nonneg.mp
  rw [H]
  have hs : 0<gScale d := by unfold gScale; positivity
  have hn := faceNormal_norm_pos p d hd hp hM hE i
  exact div_nonneg (by positivity [hh i]) hn.le

#print axioms tetra_face_inside
#print axioms actual_inball_strips
end
end OSP.PalCircumcontact
