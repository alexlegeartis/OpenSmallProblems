import PalCircumcontactTetraVolume
import PalCircumcontactHeron

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

def crossCoord3 (x y : Fin 3→ℝ) : Fin 3→ℝ := ![
  x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

def crossEuclidean3 (x y : Space) : Space :=
  WithLp.toLp 2 (crossCoord3 (WithLp.ofLp x) (WithLp.ofLp y))

def colThree (x y z : Fin 3→ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ![x i,y i,z i] j

theorem cross_det (x y z : Fin 3→ℝ) :
    (colThree x y z).det=inner3 z (crossCoord3 x y) := by
  simp [colThree,crossCoord3,det_fin_three,inner3,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

theorem cross_inner_det (x y z : Space) :
    ⟪crossEuclidean3 x y,z⟫_ℝ=(colThree (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).det := by
  rw [cross_det]
  simp [PiLp.inner_apply,crossEuclidean3,inner3,mul_comm]

theorem cross_norm_eq_Gram (x y : Space) :
    ‖crossEuclidean3 x y‖^2 = ‖x‖^2*‖y‖^2-⟪x,y⟫_ℝ^2 := by
  simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply,crossEuclidean3,WithLp.ofLp_toLp,Fin.sum_univ_three,
    RCLike.inner_apply,conj_trivial,crossCoord3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp
  ring

theorem colThree_action (M : Matrix (Fin 3) (Fin 3) ℝ) (x y z : Fin 3→ℝ) :
    colThree ((toLin' M) x) ((toLin' M) y) ((toLin' M) z) = M*(colThree x y z) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply,colThree,toLin'_apply,Matrix.mulVec,dotProduct,Matrix.cons_val_two] <;> ring

theorem cross_axes_eq (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hE : deficitSum p d<1) (hM : gramSolid p d) (x y : Fin 3→ℝ) :
    crossEuclidean3 (axesLinear p x) (axesLinear p y) =
      ((axesMatrix p).det/gScale d) • dualVector p d hM (crossCoord3 x y) := by
  apply ext_inner_right ℝ
  intro a
  obtain ⟨z,rfl⟩ := (axesLinear_bijective p d hd hp hE).2 a
  rw [cross_inner_det,←axesMatrix_apply,←axesMatrix_apply,←axesMatrix_apply,colThree_action,det_mul,
    cross_det,real_inner_smul_left,real_inner_comm (axesLinear p z),axes_inner_dual p d hd]
  have hg : gScale d≠0 := by unfold gScale; positivity
  field_simp

theorem axes_diff_vertex (p : Fin 4→Space) (i j : Fin 4) :
    p i-p j=axesLinear p (refSign i-refSign j) := by
  rw [map_sub]
  have hi := axisPoint_vertex p i
  have hj := axisPoint_vertex p j
  unfold axisPoint at hi hj
  rw [←hi,←hj]
  abel

theorem dualVector_smul (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k : Fin 3→ℝ) (t : ℝ) :
    dualVector p d hM (t • k)=t • dualVector p d hM k := by
  unfold dualVector
  rw [←map_smul]
  apply congrArg
  apply (gramAct_bijective _ _ (Classical.choose_spec hM).1 (Classical.choose_spec hM).2).1
  rw [map_smul]
  change act3 (gramShape p d) (dualCoord p d hM (t • k)) = t • act3 (gramShape p d) (dualCoord p d hM k)
  simp only [dualCoord_eq]

def refFaceSign (i : Fin 4) : ℝ := ![4,-4,4,-4] i

theorem ref_face_cross (i : Fin 4) :
    crossCoord3 (refSign (i+2)-refSign (i+1)) (refSign (i+3)-refSign (i+1)) =
      refFaceSign i • refSign i := by
  fin_cases i
  all_goals first
  | change crossCoord3 (refSign 2-refSign 1) (refSign 3-refSign 1) = (4:ℝ) • refSign 0
  | change crossCoord3 (refSign 3-refSign 2) (refSign 0-refSign 2) = (-4:ℝ) • refSign 1
  | change crossCoord3 (refSign 0-refSign 3) (refSign 1-refSign 3) = (4:ℝ) • refSign 2
  | change crossCoord3 (refSign 1-refSign 0) (refSign 2-refSign 0) = (-4:ℝ) • refSign 3
  all_goals ext j <;> fin_cases j <;> norm_num [crossCoord3,refFaceSign,refSign,Pi.smul_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]

theorem refFaceSign_abs (i : Fin 4) : |refFaceSign i|=4 := by
  fin_cases i <;> norm_num [refFaceSign,Matrix.cons_val_two,Matrix.cons_val_three]

theorem tetraFaceArea_cross (p : Fin 4→Space) (i : Fin 4) :
    tetraFaceArea p i=‖crossEuclidean3 (p (i+2)-p (i+1)) (p (i+3)-p (i+1))‖/2 := by
  unfold tetraFaceArea sqrtGramFaceArea
  rw [←cross_norm_eq_Gram,Real.sqrt_sq (norm_nonneg _)]

theorem tetraFace_area_height (hs : UnitSimplexVolume3) (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (w : Fin 4→ℝ) (i : Fin 4) :
    tetraFaceArea p i*faceHeight p d hM w i = 3*volume3 (tetraOf p)*w i := by
  have hE1 := hE.2.trans_lt (by norm_num : (39/100:ℝ)<1)
  have hv := faceNormal_norm_pos p d hd hp hM hE i
  unfold faceHeight
  have hs0 : 0<gScale d := by unfold gScale; positivity
  rw [tetraFaceArea_cross,axes_diff_vertex,axes_diff_vertex,cross_axes_eq p d hd hp hE1 hM,
    ref_face_cross,dualVector_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hs0,
    Real.norm_eq_abs,refFaceSign_abs,tetraOf_volume_exact hs p d hd hp hE1,outwardFace,norm_neg]
  have hg : gScale d≠0 := hs0.ne'
  have hf : ‖dualVector p d hM (refSign i)‖≠0 := by simpa [outwardFace] using hv.ne'
  field_simp
  ring
end
end OSP.PalCircumcontact
