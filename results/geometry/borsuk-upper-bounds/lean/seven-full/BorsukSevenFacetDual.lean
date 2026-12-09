import BorsukSevenThinFacetNormals
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_facet_dual_resolution (b : AffineBasis (Fin 8) ℝ E7)
    (w : Fin 8 → ℝ) (y : Fin 8 → E7)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • b j=0)
    (hrepr : ∀ j x, b.coord j x=w j*(1-⟪y j,x⟫)) :
    (∑ j,w j • y j=0) ∧ (∀ x : E7, -(∑ j,(w j*⟪x,b j⟫) • y j)=x) := by
  have hlinear (x : E7) : -(∑ j,(w j*⟪y j,x⟫) • b j)=x := by
    have h := b.linear_combination_coord_eq_self x
    simp_rw [hrepr, mul_sub,mul_one,sub_smul,Finset.sum_sub_distrib,hc,zero_sub] at h
    exact h
  constructor
  · apply ext_inner_left ℝ
    intro x
    have h := b.sum_coord_apply_eq_one x
    simp_rw [hrepr,mul_sub,mul_one,Finset.sum_sub_distrib,hW] at h
    rw [inner_sum,inner_zero_right]
    simp_rw [real_inner_smul_right,real_inner_comm (y _) x]
    linarith only [h]
  · intro x
    apply ext_inner_left ℝ
    intro u
    have h := congrArg (fun z : E7=>⟪x,z⟫) (hlinear u)
    simp only [inner_neg_right,inner_sum,real_inner_smul_right] at h ⊢
    simp_rw [real_inner_comm u (y _)] at h
    rw [real_inner_comm u x] at h
    convert h using 1
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>by ring)

#print axioms seven_facet_dual_resolution
end OSP.Borsuk
