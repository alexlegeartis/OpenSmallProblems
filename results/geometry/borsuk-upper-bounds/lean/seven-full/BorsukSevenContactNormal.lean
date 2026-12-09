import BorsukSevenMiddleContactChart
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators InnerProductSpace
namespace OSP.Borsuk

abbrev E7 := EuclideanSpace ℝ (Fin 7)

theorem seven_contact_span_eq {p : Fin 7 → E7} {w : Fin 7 → ℝ}
    (hw : ∑ i,w i=1) (hc : ∑ i,w i • p i=0) :
    Submodule.span ℝ (Set.range p)=vectorSpan ℝ (Set.range p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hm (j : Fin 7) : p i-p j ∈ vectorSpan ℝ (Set.range p) := by
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ p j]
      exact Submodule.subset_span ⟨i,rfl⟩
    have he : (∑ j,w j • (p i-p j))=p i := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_smul,hw,hc,one_smul,sub_zero]
    rw [← he]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (hm j)
  · rw [vectorSpan_range_eq_span_range_vsub_right ℝ p 0]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i,rfl⟩) (Submodule.subset_span ⟨0,rfl⟩)

theorem seven_contact_normal {p : Fin 7 → E7} {w : Fin 7 → ℝ}
    (ha : AffineIndependent ℝ p) (hw : ∑ i,w i=1) (hc : ∑ i,w i • p i=0) :
    ∃ e : E7, ‖e‖=1 ∧
      (Submodule.span ℝ (Set.range p))ᗮ = ℝ ∙ e ∧
      (∀ i, ⟪p i,e⟫_ℝ =0) := by
  let V := Submodule.span ℝ (Set.range p)
  have hdim : Module.finrank ℝ V=6 := by
    dsimp [V]
    convert ha.finrank_vectorSpan (n:=6) (by decide) using 1
    exact congrArg (fun K : Submodule ℝ E7 => Module.finrank ℝ K) (seven_contact_span_eq hw hc)
  have ht := V.finrank_add_finrank_orthogonal
  have htotal : Module.finrank ℝ E7=7 := by simp [E7]
  have hdim' : Module.finrank ℝ Vᗮ=1 := by omega
  have hi : Nontrivial Vᗮ := (Module.finrank_pos_iff (R:=ℝ)).mp (by omega)
  letI := hi
  obtain ⟨u,hu⟩ := exists_ne (0 : Vᗮ)
  have hune : (u:E7)≠0 := fun h => hu (Subtype.ext h)
  let e : E7 := ‖(u:E7)‖⁻¹ • (u:E7)
  have hnorm : ‖e‖=1 := by
    rw [show ‖e‖=‖‖(u:E7)‖⁻¹‖*‖(u:E7)‖ from norm_smul _ _,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hune)]
  have he : e ∈ Vᗮ := Vᗮ.smul_mem _ u.property
  have hen : e≠0 := by intro h; rw [h,norm_zero] at hnorm; norm_num at hnorm
  have heq : (ℝ ∙ e) = Vᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ he))
    rw [hdim',finrank_span_singleton hen]
  exact ⟨e,hnorm,heq.symm,fun i => V.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨i,rfl⟩) he⟩

#print axioms seven_contact_normal
end OSP.Borsuk
