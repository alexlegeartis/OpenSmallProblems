import BorsukSevenFacetDual
import Mathlib.Analysis.Normed.Module.Convex
open scoped BigOperators
namespace OSP.Borsuk

/-- Positive coefficients with different total masses can be padded at the
origin, giving a common diameter estimate without adding a mass-difference
term. -/
theorem padded_convex_combination_distance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (Y : ι → E) (l m : ι → ℝ) {M R : ℝ}
    (hM : 0≤M) (hR : 0≤R) (hl : ∀ j,0≤l j) (hm : ∀ j,0≤m j)
    (hlM : ∑ j,l j≤M) (hmM : ∑ j,m j≤M)
    (hY : ∀ j,‖Y j‖≤R) (hYY : ∀ j k,‖Y j-Y k‖≤R) :
    ‖(∑ j,l j • Y j)-(∑ j,m j • Y j)‖≤M*R := by
  classical
  by_cases h : M=0
  · subst M
    have hl0 (i : ι) : l i=0 := le_antisymm
      ((Finset.single_le_sum (fun j _=>hl j) (Finset.mem_univ i)).trans hlM) (hl i)
    have hm0 (i : ι) : m i=0 := le_antisymm
      ((Finset.single_le_sum (fun j _=>hm j) (Finset.mem_univ i)).trans hmM) (hm i)
    simp [hl0,hm0]
  · have hpos : 0<M := lt_of_le_of_ne hM (fun he=>h he.symm)
    let P : Option ι → E := fun j=>j.elim 0 Y
    let X : Set E := Set.range P
    have hXd : Metric.diam X≤R := by
      apply Metric.diam_le_of_forall_dist_le hR
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rw [dist_eq_norm]
      cases i <;> cases j
      · simp [P,hR]
      · simpa [P] using hY _
      · simpa [P] using hY _
      · exact hYY _ _
    have hx (a : ι → ℝ) (ha : ∀ j,0≤a j) (haM : ∑ j,a j≤M) :
        M⁻¹ • (∑ j,a j • Y j)∈convexHull ℝ X := by
      let W : Option ι → ℝ := fun j=>j.elim (1-(∑ j,a j)/M) (fun k=>a k/M)
      refine mem_convexHull_of_exists_fintype W P ?_ ?_ (fun j=>⟨j,rfl⟩) ?_
      · intro j
        cases j with
        | none => exact sub_nonneg.mpr ((div_le_one hpos).2 haM)
        | some j => exact div_nonneg (ha j) hM
      · rw [Fintype.sum_option]
        change (1-(∑ j,a j)/M)+(∑ j,a j/M)=1
        rw [←Finset.sum_div]
        ring
      · rw [Fintype.sum_option]
        simp only [W,P,Option.elim_none,Option.elim_some,smul_zero,zero_add,Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _=>by rw [smul_smul]; congr 1; ring
    have hh := Metric.dist_le_diam_of_mem
      (isBounded_convexHull.mpr (Set.finite_range P).isBounded)
      (hx l hl hlM) (hx m hm hmM)
    rw [convexHull_diam,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hpos] at hh
    have hy := (hh.trans hXd)
    rw [inv_mul_eq_div] at hy
    exact (div_le_iff₀ hpos).mp hy |>.trans_eq (mul_comm R M)

#print axioms padded_convex_combination_distance
end OSP.Borsuk
