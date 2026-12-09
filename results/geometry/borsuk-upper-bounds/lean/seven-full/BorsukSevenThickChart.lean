import BorsukSevenThickSupport
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

/-- The horizontal component of a waist point is a translated positive
combination of the non-pole dual facet vectors. -/
theorem seven_thick_support_chart
    (b : AffineBasis (Fin 8) ℝ E7) (w : Fin 8 → ℝ) (y : Fin 8 → E7)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • b j=0)
    (hrepr : ∀ j x,b.coord j x=w j*(1-⟪y j,x⟫))
    (Q : E7 →ₗ[ℝ] E7) (x : E7) (c : ℝ) :
    Q x = -(w 0*(⟪x,b 0⟫+c)) • Q (y 0)
      - ∑ j : Fin 7,(w j.succ*(⟪x,b j.succ⟫+c)) • Q (y j.succ) := by
  obtain ⟨hn,hr⟩ := seven_facet_dual_resolution b w y hW hc hrepr
  have hQ : Q x = -(∑ j,(w j*⟪x,b j⟫) • Q (y j)) := by
    have h := congrArg Q (hr x)
    simp only [map_neg,map_sum,map_smul] at h
    exact h.symm
  have hY : ∑ j,w j • Q (y j)=0 := by
    have h := congrArg Q hn
    simpa only [map_sum,map_smul,map_zero] using h
  have hsum : (∑ j,(w j*(⟪x,b j⟫+c)) • Q (y j))=
      ∑ j,(w j*⟪x,b j⟫) • Q (y j) := by
    simp only [mul_add,add_smul,Finset.sum_add_distrib]
    have h : (∑ j,(w j*c) • Q (y j))=c • (∑ j,w j • Q (y j)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _=>by rw [smul_smul,mul_comm]
    simp [h,hY]
  rw [hQ,←hsum,Fin.sum_univ_succ,neg_add,neg_smul,sub_eq_add_neg]

theorem seven_thick_waist_mass (p : Fin 8 → E7) (w : Fin 8 → ℝ)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0) (x : E7) (c : ℝ) :
    ∑ j : Fin 7,w j.succ*(⟪x,p j.succ⟫+c)=(1-w 0)*c-w 0*⟪x,p 0⟫ := by
  have hd : ∑ j,w j*⟪x,p j⟫=0 := by
    have h := congrArg (fun z : E7=>⟪x,z⟫) hc
    simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using h
  have h : ∑ j,w j*(⟪x,p j⟫+c)=c := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hW,hd,one_mul,zero_add]
  rw [Fin.sum_univ_succ] at h
  linarith only [h]

#print axioms seven_thick_support_chart
#print axioms seven_thick_waist_mass
end OSP.Borsuk
