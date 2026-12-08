import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Topology

namespace OSP.PalCircumcontact
open Set Matrix MeasureTheory
open scoped Pointwise

theorem matrix_image_volume {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.det≠0) (S : Set (Fin n→ℝ)) (hS : IsCompact S) :
    volume ((toLin' M) '' S)=ENNReal.ofReal |M.det| *volume S := by
  have hC : Continuous (toLin' M : (Fin n→ℝ) → (Fin n→ℝ)) := LinearMap.continuous_on_pi _
  have hc := hS.image hC
  have he := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have hj : Function.Injective (toLin' M) := by
    intro x y h
    have h' := congrArg (toLin' M⁻¹) h
    change (toLin' M⁻¹).comp (toLin' M) x=(toLin' M⁻¹).comp (toLin' M) y at h'
    rw [←toLin'_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),toLin'_one] at h'
    exact h'
  have hv : ENNReal.ofReal (|M.det|⁻¹) * volume ((toLin' M) '' S)=volume S := by
    have H := congrArg (fun μ : Measure (Fin n→ℝ) => μ ((toLin' M) '' S)) he
    rw [Measure.map_apply hC.measurable hc.measurableSet,preimage_image_eq _ hj,
      Measure.smul_apply,smul_eq_mul,abs_inv] at H
    exact H.symm
  have hPos := abs_pos.mpr hM
  have hf : ENNReal.ofReal |M.det| *ENNReal.ofReal (|M.det|⁻¹)=1 := by
    rw [←ENNReal.ofReal_mul hPos.le,mul_inv_cancel₀ hPos.ne',ENNReal.ofReal_one]
  rw [←hv,←mul_assoc,hf,one_mul]

theorem matrix_affine_image_volume {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.det≠0) (b : Fin n→ℝ) (S : Set (Fin n→ℝ)) (hS : IsCompact S) :
    volume ((fun x => b+(toLin' M) x) '' S)=ENNReal.ofReal |M.det| *volume S := by
  have hh : ((fun x => b+(toLin' M) x) '' S) = (fun x : Fin n→ℝ => b+x) '' ((toLin' M) '' S) := (image_image _ _ _).symm
  rw [hh]
  exact (measure_vadd volume b _).trans (matrix_image_volume M hM S hS)

#print axioms matrix_affine_image_volume
end OSP.PalCircumcontact
