import PalCircumcontactDual
import PalCircumcontactReferenceTetra

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem chartWeight_eq_of_balanced (w : Fin 4→ℝ) (hw : (∑ i,w i)=1) (i : Fin 4) :
    chartWeight (equilibriumCoord w) i=w i := by
  rw [Fin.sum_univ_four] at hw
  fin_cases i <;> simp [chartWeight,equilibriumCoord,inner3,refSign,Fin.sum_univ_three,Fin.sum_univ_four,
    Matrix.cons_val_two] <;> linarith only [hw]

def outwardFace (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (i : Fin 4) : Space :=
  -dualVector p d hM (refSign i)

def faceUnit (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (i : Fin 4) : Space :=
  ‖outwardFace p d hM i‖⁻¹ • outwardFace p d hM i

def faceHeight (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) (i : Fin 4) : ℝ :=
  4*gScale d*w i/‖outwardFace p d hM i‖

theorem faceNormal_norm_pos (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i : Fin 4) :
    0<‖outwardFace p d hM i‖ := by
  have hs : 0<gScale d := by unfold gScale; positivity
  have ht : 0<1+deficitSum p d/2 := by have := hE.1; linarith
  have ha : normSq3 (refSign i)=3 := by
    fin_cases i <;> norm_num [normSq3,refSign,Fin.sum_univ_three,Matrix.cons_val_two]
  have hh := (actual_dual_norm_bounds p d hd hp hM hE (refSign i)).1
  rw [ha] at hh
  have H := (mul_pos hs (div_pos (by norm_num : (0:ℝ)<3) ht)).trans_le hh
  unfold outwardFace
  rw [norm_neg]
  apply lt_of_le_of_ne (norm_nonneg _)
  intro h
  rw [←h,zero_pow (by decide)] at H
  linarith only [H]

theorem faceUnit_norm (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i : Fin 4) :
    ‖faceUnit p d hM i‖=1 := by
  have h := faceNormal_norm_pos p d hd hp hM hE i
  unfold faceUnit
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']

theorem faceUnit_negative (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i j : Fin 4) (hij : i≠j) :
    ⟪faceUnit p d hM i,faceUnit p d hM j⟫_ℝ<0 := by
  have hi := faceNormal_norm_pos p d hd hp hM hE i
  have hj := faceNormal_norm_pos p d hd hp hM hE j
  have h := shape_face_normals_negative p d hd hp hM hE i j hij
  unfold faceUnit
  rw [real_inner_smul_left,real_inner_smul_right]
  simp only [outwardFace,inner_neg_left,inner_neg_right,neg_neg]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hi) (mul_neg_of_pos_of_neg (inv_pos.mpr hj) h)

theorem faceUnit_inner_subheight (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hM : gramSolid p d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0)
    (i : Fin 4) (y : Fin 3→ℝ) :
    faceHeight p d hM w i - ⟪faceUnit p d hM i,axisPoint p y⟫_ℝ =
      4*gScale d*chartWeight y i/‖outwardFace p d hM i‖ := by
  have h := point_inner_dual p d hd hM w hw hbal y (refSign i)
  have hI : inner3 (y-equilibriumCoord w) (refSign i) =
      4*(chartWeight y i-w i) := by
    have he := chartWeight_eq_of_balanced w hw i
    unfold chartWeight at he ⊢
    simp only [inner3,Pi.sub_apply,Fin.sum_univ_three] at he ⊢
    nlinarith only [he]
  rw [hI] at h
  unfold faceHeight faceUnit
  rw [real_inner_smul_left]
  simp only [outwardFace,inner_neg_left,h,norm_neg]
  ring

def tetraOf (p : Fin 4→Space) : Set Space := convexHull ℝ (range p)

def axisAffine (p : Fin 4→Space) : (Fin 3→ℝ) →ᵃ[ℝ] Space where
  toFun := axisPoint p
  linear := axesLinear p
  map_vadd' x v := by
    change affineCenter p+axesLinear p (v+x)=axesLinear p v+(affineCenter p+axesLinear p x)
    rw [map_add]
    abel

theorem axis_tetra_iff (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (hE : deficitSum p d<1) (y : Fin 3→ℝ) :
    axisPoint p y∈tetraOf p ↔ ∀ i,0≤chartWeight y i := by
  have hi := (axesLinear_bijective p d hd hp hE).1
  have hI : Function.Injective (axisPoint p) := by
    intro x y h
    apply hi
    exact add_left_cancel h
  have h : (axisAffine p) '' range refSign=range p := by
    rw [←range_comp]
    congr 1
    funext i
    exact axisPoint_vertex p i
  have h' := (axisAffine p).image_convexHull (range refSign)
  rw [h] at h'
  rw [←chart_tetra,←show (axisAffine p) '' (convexHull ℝ (range refSign))=tetraOf p from h']
  constructor
  · rintro ⟨z,hz,hzy⟩
    exact hI hzy ▸ hz
  · intro h; exact ⟨y,h,rfl⟩

#print axioms faceUnit_inner_subheight
#print axioms axis_tetra_iff
end
end OSP.PalCircumcontact
