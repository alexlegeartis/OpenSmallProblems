import BorsukSevenThinFacet
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

/-- The facet functions of a centered simplex determine distinct outward
unit normals and positive facet distances. -/
theorem seven_facet_normals (b : AffineBasis (Fin 8) ℝ E7)
    (w : Fin 8 → ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1) (hc : ∑ i,w i • b i=0) :
    ∃ h : Fin 8 → ℝ, ∃ n : Fin 8 → E7,
      (∀ i,0<h i) ∧ (∀ i,‖n i‖=1) ∧ Function.Injective n ∧
      (∀ i x,b.coord i x=w i*(1-⟪n i,x⟫/h i)) := by
  have hzero (i : Fin 8) : b.coord i 0=w i := by
    have hh := b.coord_apply_combination_of_mem (w:=w) (Finset.mem_univ i) hW
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hW,hc] at hh
    exact hh
  let g (i : Fin 8) : E7 :=
    (InnerProductSpace.toDual ℝ E7).symm (LinearMap.toContinuousLinearMap (b.coord i).linear)
  have hg (i : Fin 8) (x : E7) : ⟪g i,x⟫=(b.coord i).linear x :=
    InnerProductSpace.toDual_symm_apply
  have he (i : Fin 8) (x : E7) : b.coord i x = ⟪g i,x⟫+w i := by
    rw [hg,←hzero]
    exact congrFun (b.coord i).decomp x
  have hg0 (i : Fin 8) : g i≠0 := by
    intro hh
    let j := i+1
    have hji : i≠j := by dsimp [j]; omega
    have hx := he i (b j)
    rw [b.coord_apply_ne hji,hh,inner_zero_left,zero_add] at hx
    linarith only [hx,hw i]
  let h (i : Fin 8) := w i/‖g i‖
  let n (i : Fin 8) := -(‖g i‖⁻¹) • g i
  have hgn (i : Fin 8) : 0<‖g i‖ := norm_pos_iff.mpr (hg0 i)
  have hp (i : Fin 8) : 0<h i := div_pos (hw i) (hgn i)
  have hn (i : Fin 8) : ‖n i‖=1 := by
    simp [n,norm_smul,(hgn i).ne']
  have hrepr (i : Fin 8) (x : E7) : b.coord i x=w i*(1-⟪n i,x⟫/h i) := by
    rw [he]
    dsimp [h,n]
    rw [real_inner_smul_left]
    field_simp [(hgn i).ne',(hw i).ne']
    <;> ring
  have hplane (i j : Fin 8) (hij : i≠j) : ⟪n i,b j⟫=h i := by
    have hx := b.coord_apply_ne hij
    rw [hrepr] at hx
    have hh : 1-⟪n i,b j⟫/h i=0 := (mul_eq_zero.mp hx).resolve_left (hw i).ne'
    exact (by simpa using (div_eq_iff (hp i).ne').mp (show ⟪n i,b j⟫/h i=1 by linarith only [hh]))
  refine ⟨h,n,hp,hn,?_,hrepr⟩
  intro i j hEq
  by_contra hij
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 8, i≠k ∧ j≠k := by
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact ⟨1,by omega,by omega⟩
    · by_cases hj1 : j=1
      · exact ⟨2,by omega,by omega⟩
      · exact ⟨1,by omega,hj1⟩
    · by_cases hi1 : i=1
      · exact ⟨2,by omega,by omega⟩
      · exact ⟨1,hi1,by omega⟩
    · exact ⟨0,hi,hj⟩
  have hh : h i = h j := by rw [←hplane i k hki,hEq,hplane j k hkj]
  have heq : ⟪n i,b i⟫=h i := by rw [hEq,hplane j i (fun hh => hij hh.symm),hh]
  have h1 := b.coord_apply_eq i
  rw [hrepr,heq,div_self (hp i).ne',sub_self,mul_zero] at h1
  norm_num at h1

#print axioms seven_facet_normals
end OSP.Borsuk
