import PalCircumcontactWidths
import PalCircumcontactCrossVolume

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

theorem ref_strip_ends (i : Fin 3) :
    refSign (ePairPlus i).1 i=1 ∧ refSign (ePairPlus i).2 i=1 ∧
    refSign (ePairMinus i).1 i= -1 ∧ refSign (ePairMinus i).2 i= -1 := by
  fin_cases i <;> norm_num [ePairPlus,ePairMinus,refSign,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]

theorem strip_levels_diff (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) (i : Fin 3) :
    stripEdgeLevel p d hM w i 1 - stripEdgeLevel p d hM w i (-1)=stripWidth p d hM i := by
  unfold stripEdgeLevel
  ring

theorem strip_ends_physical (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d)
    (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0) (i : Fin 3) :
    ⟪stripUnit p d hM i,p (ePairPlus i).1⟫_ℝ=stripEdgeLevel p d hM w i 1 ∧
    ⟪stripUnit p d hM i,p (ePairPlus i).2⟫_ℝ=stripEdgeLevel p d hM w i 1 ∧
    ⟪stripUnit p d hM i,p (ePairMinus i).1⟫_ℝ=stripEdgeLevel p d hM w i (-1) ∧
    ⟪stripUnit p d hM i,p (ePairMinus i).2⟫_ℝ=stripEdgeLevel p d hM w i (-1) := by
  have h (j : Fin 4) : ⟪stripUnit p d hM i,p j⟫_ℝ=stripEdgeLevel p d hM w i (refSign j i) := by
    rw [←axisPoint_vertex p j,stripUnit_height p d hd hM w hw hbal]
  obtain ⟨h1,h2,h3,h4⟩ := ref_strip_ends i
  exact ⟨(h _).trans (congrArg _ h1),(h _).trans (congrArg _ h2),
    (h _).trans (congrArg _ h3),(h _).trans (congrArg _ h4)⟩

def refStripSign (i : Fin 3) : ℝ := ![-8,8,-8] i

theorem ref_strip_cross (i : Fin 3) :
    crossCoord3 (refSign (ePairPlus i).2-refSign (ePairPlus i).1)
      (refSign (ePairMinus i).2-refSign (ePairMinus i).1) = refStripSign i • axisUnit i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [crossCoord3,refStripSign,refSign,Pi.smul_apply,axisUnit,
    ePairPlus,ePairMinus,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]

theorem refStripSign_abs (i : Fin 3) : |refStripSign i|=8 := by
  fin_cases i <;> norm_num [refStripSign,Matrix.cons_val_two]

theorem strip_cross_width_volume (hs : UnitSimplexVolume3) (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hM : gramSolid p d) (hE : deficitSum p d<1)
    (i : Fin 3) :
    ‖crossEuclidean3 (p (ePairPlus i).2-p (ePairPlus i).1)
      (p (ePairMinus i).2-p (ePairMinus i).1)‖ * stripWidth p d hM i =
        6*volume3 (tetraOf p) := by
  have hs0 : 0<gScale d := by unfold gScale; positivity
  have hn := (dual_axis_norm_pos p d hd hM i).ne'
  unfold stripWidth
  rw [axes_diff_vertex,axes_diff_vertex,cross_axes_eq p d hd hp hE hM,ref_strip_cross,dualVector_smul,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hs0,Real.norm_eq_abs,refStripSign_abs,
    tetraOf_volume_exact hs p d hd hp hE]
  field_simp
  ring

#print axioms strip_cross_width_volume
end
end OSP.PalCircumcontact
