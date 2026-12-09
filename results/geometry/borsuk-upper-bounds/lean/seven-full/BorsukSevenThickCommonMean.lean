import BorsukSevenThickEnvelope
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem two_facets_share_mean
    (p : AffineBasis (Fin 8) ℝ E7) (w : Fin 8 → ℝ) (y : Fin 8 → E7)
    {i j : Fin 8} (hij : i≠j)
    {r P : ℝ} (hr : 0≤r) (hP : P<1/2)
    (hw₀ : ∀ k,0<w k) (hw : ∀ k,w k≤P) (hn : ∀ k,‖p k‖≤r)
    (hrepr : ∀ k x,p.coord k x=w k*(1-⟪y k,x⟫)) :
    ∃ a : E7, ‖a‖≤2*r*P/(1-2*P) ∧ ⟪y i,a⟫=1 ∧ ⟪y j,a⟫=1 := by
  have hs : 0<1-w i-w j := by linarith only [hw i,hw j,hP]
  have hb : 0<1-2*P := by linarith only [hP]
  have hp : 0≤P := (hw₀ i).le.trans (hw i)
  have hdiag (k : Fin 8) : w k*⟪y k,p k⟫ = w k-1 := by
    have g := p.coord_apply_eq k
    rw [hrepr] at g
    linarith only [g]
  have hoff (k l : Fin 8) (hne : k≠l) : ⟪y k,p l⟫ = 1 := by
    have g := p.coord_apply_ne hne
    rw [hrepr] at g
    have hh := (mul_eq_zero.mp g).resolve_left (hw₀ k).ne'
    linarith only [hh]
  let a : E7 := (1-w i-w j)⁻¹ • (-(w i • p i+w j • p j))
  have he (k l : Fin 8) (hkl : k≠l) :
      ⟪y k,(1-w k-w l)⁻¹ • (-(w k • p k+w l • p l))⟫=1 := by
    have hh : 0<1-w k-w l := by linarith only [hw k,hw l,hP]
    rw [real_inner_smul_right,inner_neg_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,hdiag,hoff k l hkl,mul_one]
    field_simp [hh.ne']
    ring
  refine ⟨a,?_,he i j hij,?_⟩
  · dsimp [a]
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_eq_div]
    have hA : ‖w i • p i+w j • p j‖≤2*r*P := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hw₀ i),abs_of_pos (hw₀ j)]
      have hi := mul_le_mul (hw i) (hn i) (norm_nonneg _) hp
      have hj := mul_le_mul (hw j) (hn j) (norm_nonneg _) hp
      nlinarith only [hi,hj]
    exact div_le_div₀ (by positivity) hA hb (by linarith only [hw i,hw j])
  · have hh := he j i hij.symm
    simpa only [a,show 1-w i-w j=1-w j-w i by ring,add_comm (w i • p i) (w j • p j)] using hh

#print axioms two_facets_share_mean
end OSP.Borsuk
