import BorsukSevenThickDiameter
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thick_pole_dual_bound (p : AffineBasis (Fin 8) ℝ E7)
    (w : Fin 8 → ℝ) (y : Fin 8 → E7) (D : Fin 8 → ℝ) (Q : E7 →ₗ[ℝ] E7)
    {ell H : ℝ} (hH : 0<H) (hw : ∀ j,0≤w j) (hD : ∀ j,0≤D j)
    (hY : ∀ j,‖Q (y j)‖≤1/H)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hrepr : ∀ j x,p.coord j x=w j*(1-⟪y j,x⟫)) (hQ : Q (p 0)=0)
    (hrow : ∑ j,w j*D j=ell-w 0)
    (hg : ∀ j,2*⟪p 0,p j⟫=D j-ell+(if j=0 then 1 else 0)) :
    ‖(w 0) • Q (y 0)‖ ≤ (ell-w 0)/H := by
  classical
  obtain ⟨hn,hr⟩ := seven_facet_dual_resolution p w y hW hc hrepr
  have ht : ∑ j,(w j*(2*⟪p 0,p j⟫)) • Q (y j)=0 := by
    have hx := congrArg Q (hr (p 0))
    simp only [map_neg,map_sum,map_smul,hQ,neg_eq_zero] at hx
    have hh : (∑ j,(w j*(2*⟪p 0,p j⟫)) • Q (y j))=
        (2:ℝ) • (∑ j,(w j*⟪p 0,p j⟫) • Q (y j)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _=>by rw [smul_smul]; congr 1; ring
    simp [hh,hx]
  have hY0 : ∑ j,w j • Q (y j)=0 := by
    have hp := congrArg Q hn
    simpa only [map_sum,map_smul,map_zero] using hp
  have he : ∑ j,(w j*ell) • Q (y j)=0 := by
    have hx : (∑ j,(w j*ell) • Q (y j))=ell • (∑ j,w j • Q (y j)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _=>by rw [smul_smul,mul_comm]
    simp [hx,hY0]
  have hf : (∑ j,(w j*(if j=0 then (1:ℝ) else 0)) • Q (y j))=w 0 • Q (y 0) := by
    rw [Finset.sum_eq_single (0:Fin 8)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp_rw [hg,mul_add,mul_sub,add_smul,sub_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,he,hf,sub_zero] at ht
  have hnorm := norm_sum_le Finset.univ (fun j=>(w j*D j) • Q (y j))
  rw [show (∑ j,(w j * D j) • Q (y j))= -(w 0 • Q (y 0)) by
    exact eq_neg_of_add_eq_zero_left ht, norm_neg] at hnorm
  apply hnorm.trans
  calc
    _ ≤ ∑ j,(w j*D j)*(1/H) := Finset.sum_le_sum fun j _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw j) (hD j))]
      exact mul_le_mul_of_nonneg_left (hY j) (mul_nonneg (hw j) (hD j))
    _ = (ell-w 0)/H := by rw [← Finset.sum_mul,hrow]; simp [div_eq_mul_inv]

#print axioms seven_thick_pole_dual_bound
end OSP.Borsuk
