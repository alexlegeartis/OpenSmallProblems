import PalCircumcontactFaces
import PalCircumcontactMatrixVolume

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

def axesMatrix (p : Fin 4→Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (affineAxis p j) i

theorem axesMatrix_apply (p : Fin 4→Space) (x : Fin 3→ℝ) :
    (toLin' (axesMatrix p)) x=WithLp.ofLp (axesLinear p x) := by
  ext i
  change (∑ j,axesMatrix p i j*x j)=(WithLp.ofLp (∑ j,x j • affineAxis p j)) i
  simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl; intro j hj
  unfold axesMatrix
  ring

theorem axesMatrix_gram (p : Fin 4→Space) (d : ℝ) (hd : 0<d) :
    (axesMatrix p)ᵀ*(axesMatrix p)=gScale d • gramShape p d := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, (affineAxis p i) k*(affineAxis p j) k) =
    gScale d*(⟪affineAxis p i,affineAxis p j⟫_ℝ/gScale d)
  rw [mul_div_cancel₀ _ (by unfold gScale; positivity)]
  rw [PiLp.inner_apply]
  simp [mul_comm]

theorem axesMatrix_det_ne (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hE : deficitSum p d<1) : (axesMatrix p).det≠0 := by
  have hi : Function.Injective (toLin' (axesMatrix p)) := by
    intro x y h
    apply (axesLinear_bijective p d hd hp hE).1
    rw [axesMatrix_apply,axesMatrix_apply] at h
    exact (congrArg (WithLp.toLp 2) h)
  rw [←LinearMap.det_toLin',ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff]
  exact LinearMap.ker_eq_bot.mpr hi

theorem axesMatrix_det_sq (p : Fin 4→Space) (d : ℝ) (hd : 0<d) :
    (axesMatrix p).det^2=(gScale d)^3*(gramShape p d).det := by
  have H := congrArg Matrix.det (axesMatrix_gram p d hd)
  simpa only [det_mul,det_transpose,det_smul,Fintype.card_fin,pow_two] using H

def affineCoordinateModel (p : Fin 4→Space) (y : Fin 3→ℝ) : Fin 3→ℝ :=
  WithLp.ofLp (affineCenter p)+(toLin' (axesMatrix p)) y

theorem axisPoint_image_volume (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hE : deficitSum p d<1) (S : Set (Fin 3→ℝ)) (hSc : IsCompact S) :
    volume (axisPoint p '' S)=ENNReal.ofReal |(axesMatrix p).det| * volume S := by
  have hf : (WithLp.ofLp (p:=2) : Space→(Fin 3→ℝ)) '' (axisPoint p '' S)=affineCoordinateModel p '' S := by
    rw [image_image]
    congr 1
    funext z
    change WithLp.ofLp (affineCenter p+axesLinear p z)=_
    rw [WithLp.ofLp_add,←axesMatrix_apply]
    rfl
  have hC : Continuous (axisPoint p) := continuous_const.add ((axesLinear p).continuous_on_pi)
  have hA := (hSc.image hC).measurableSet
  let L := (MeasurableEquiv.toLp 2 (Fin 3→ℝ))
  have he : (L : (Fin 3→ℝ)→Space) ⁻¹' (axisPoint p '' S) = affineCoordinateModel p '' S := by
    rw [←hf]
    ext z
    change L z∈axisPoint p '' S ↔ ∃ x∈axisPoint p '' S, L.symm x=z
    constructor
    · intro hz; exact ⟨L z,hz,L.symm_apply_apply _⟩
    · rintro ⟨x,hx,hz⟩
      rwa [←hz,L.apply_symm_apply]
  have hV := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hA.nullMeasurableSet
  rw [show (WithLp.toLp 2 : (Fin 3→ℝ)→Space)=(L : (Fin 3→ℝ)→Space) from rfl,he] at hV
  rw [←hV]
  exact matrix_affine_image_volume (axesMatrix p) (axesMatrix_det_ne p d hd hp hE) _ S hSc

def refDifferences : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => refSign j.succ i-refSign 0 i

theorem refDifferences_det : refDifferences.det = -16 := by
  rw [det_fin_three]
  norm_num [refDifferences,refSign,Matrix.cons_val_two,Matrix.cons_val_three]

def simplex3 : Set (Fin 3→ℝ) :=
  convexHull ℝ (insert 0 (range (fun i : Fin 3 => Pi.single i (1:ℝ))))

/-- Classical coordinate unit simplex volume. Its dimension and Lebesgue normalization are explicit. -/
def UnitSimplexVolume3 : Prop := volume simplex3=ENNReal.ofReal (1/6:ℝ)

def refAffine : (Fin 3→ℝ) →ᵃ[ℝ] (Fin 3→ℝ) where
  toFun y := refSign 0+(toLin' refDifferences) y
  linear := toLin' refDifferences
  map_vadd' y v := by
    change refSign 0+(toLin' refDifferences) (v+y)=(toLin' refDifferences) v+(refSign 0+(toLin' refDifferences) y)
    rw [map_add]; abel

theorem refAffine_simplex : refAffine '' (insert 0 (range (fun i : Fin 3 => Pi.single i (1:ℝ))))=range refSign := by
  have h0 : refAffine 0=refSign 0 := by change refSign 0+(toLin' refDifferences) 0=_; simp
  have hs (i : Fin 3) : refAffine (Pi.single i (1:ℝ))=refSign i.succ := by
    ext j
    change refSign 0 j+((toLin' refDifferences) (Pi.single i (1:ℝ))) j=_
    simp only [toLin'_apply,mulVec_single_one,col_apply,refDifferences]
    ring
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases (mem_insert_iff.mp hx) with rfl|⟨i,rfl⟩
    · exact ⟨0,h0.symm⟩
    · exact ⟨i.succ,(hs i).symm⟩
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨0,mem_insert _ _,h0⟩
    · exact ⟨Pi.single j 1,mem_insert_of_mem _ ⟨j,rfl⟩,hs j⟩

theorem ref_tetra_volume (hs : UnitSimplexVolume3) :
    volume (convexHull ℝ (range refSign))=ENNReal.ofReal (8/3:ℝ) := by
  have h := refAffine.image_convexHull (insert (0:Fin 3→ℝ) (range (fun i : Fin 3 => Pi.single i (1:ℝ))))
  rw [refAffine_simplex] at h
  change refAffine '' simplex3=convexHull ℝ _ at h
  rw [←h]
  change volume ((fun y => refSign 0+(toLin' refDifferences) y) '' simplex3)=_
  have hfin : (insert (0:Fin 3→ℝ) (range (fun i : Fin 3 => Pi.single i (1:ℝ)))).Finite := (finite_range _).insert _
  have hSc : IsCompact simplex3 := hfin.isCompact_convexHull (𝕜:=ℝ)
  rw [matrix_affine_image_volume refDifferences (by rw [refDifferences_det]; norm_num) _ _ hSc,
     refDifferences_det,hs,←ENNReal.ofReal_mul (abs_nonneg _)]
  norm_num

theorem tetraOf_volume_exact (hs : UnitSimplexVolume3) (p : Fin 4→Space) (d : ℝ)
    (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d) (hE : deficitSum p d<1) :
    volume3 (tetraOf p)=(8/3)*|(axesMatrix p).det| := by
  have h : axisAffine p '' range refSign=range p := by
    rw [←range_comp]
    congr 1; funext i; exact axisPoint_vertex p i
  have H := (axisAffine p).image_convexHull (range refSign)
  rw [h] at H
  change axisPoint p '' convexHull ℝ (range refSign)=tetraOf p at H
  rw [←H]
  unfold volume3
  rw [axisPoint_image_volume p d hd hp hE _ ((finite_range _).isCompact_convexHull (𝕜:=ℝ)),
    ref_tetra_volume hs,←ENNReal.ofReal_mul (abs_nonneg _),ENNReal.toReal_ofReal (by positivity)]
  ring

theorem tetra_volume_gram (hs : UnitSimplexVolume3) (p : Fin 4→Space) (d : ℝ)
    (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d) (hE : deficitSum p d<1) :
    volume3 (tetraOf p)=d^3*Real.sqrt (gramShape p d).det/(6*Real.sqrt 2) := by
  let M := (gramShape p d).det
  let X := (axesMatrix p).det
  have hSQ : X^2=(gScale d)^3*M := axesMatrix_det_sq p d hd
  have hg : 0<(gScale d)^3 := by unfold gScale; positivity
  have hM : 0≤M := nonneg_of_mul_nonneg_right (hSQ ▸ sq_nonneg X) hg
  rw [tetraOf_volume_exact hs p d hd hp hE]
  change (8/3)*|X|=d^3*Real.sqrt M/(6*Real.sqrt 2)
  have hb : 0<Real.sqrt (2:ℝ) := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  simp only [mul_pow,sq_abs,hSQ,div_pow,Real.sq_sqrt hM,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  unfold gScale
  ring

#print axioms tetra_volume_gram
#print axioms tetraOf_volume_exact
end
end OSP.PalCircumcontact
