import BorsukSevenThinNormalized
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thin_nearest_chart {r H : ℝ}
    (b : AffineBasis (Fin 8) ℝ E7) (w h : Fin 8 → ℝ) (n : Fin 8 → E7)
    (hw : ∀ j,0<w j) (hh : ∀ j,0<h j)
    (hn : ∀ j,‖n j‖=1) (hi : Function.Injective n)
    (hc : ∀ j x,b.coord j x=w j*(1-⟪n j,x⟫/h j))
    (hsmall : ∃ j,h j<H) (hHr : H<r) (hr : ∀ j,‖b j‖=r) :
    ∃ (i : Fin 8) (σ : Fin 7 ≃ Fin 7) (R : ℝ) (v : Fin 7 → ℝ),
      0<h i ∧ h i<H ∧ 0<R ∧ R^2+(h i)^2=r^2 ∧
      (⟪n i,n i⟫=1) ∧
      let p := fun j => b (i.succAbove (σ j))-h i • n i
      (∀ j,0<v j) ∧ (∀ j,v j≤v 0) ∧ (∑ j,v j=1) ∧ (∑ j,v j • p j=0) ∧
      (∀ j,‖p j‖^2=R^2) ∧ (∀ j,⟪n i,p j⟫=0) ∧ AffineIndependent ℝ p := by
  classical
  obtain ⟨i,_,himin⟩ := Finset.exists_min_image Finset.univ h
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
  have hmini (j : Fin 8) : h i≤h j := himin j (Finset.mem_univ _)
  have hih : h i<H := by obtain ⟨j,hj⟩ := hsmall; exact (hmini j).trans_lt hj
  have hR2 : 0<r^2-(h i)^2 := by
    have ht := (hih.trans hHr)
    have hp : 0<r+h i := by linarith only [ht,hh i]
    nlinarith only [mul_pos (sub_pos.mpr ht) hp]
  let R := Real.sqrt (r^2-(h i)^2)
  have hR : 0<R := Real.sqrt_pos.2 hR2
  have hRR : R^2=r^2-(h i)^2 := Real.sq_sqrt hR2.le
  obtain ⟨u,hui,hup,huW,huc,huR,_⟩ :=
    seven_nearest_facet_projection b w h n i hw hh hmini hn hi hc hr
  let u' := u ∘ i.succAbove
  let q := fun j => b (i.succAbove j)-h i • n i
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ u'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 7)).Nonempty)
  let σ := Equiv.swap (0:Fin 7) k
  have hW : ∑ j,u' j=1 := by
    rw [Fin.sum_univ_succAbove _ i,hui,zero_add] at huW
    exact huW
  have hcenter : ∑ j,u' j • q j=0 := by
    rw [Fin.sum_univ_succAbove _ i,hui,zero_smul,zero_add] at huc
    exact huc
  have hunit : ⟪n i,n i⟫=1 := by rw [real_inner_self_eq_norm_sq,hn]; norm_num
  have hA : AffineIndependent ℝ q := by
    have hh := (b.ind.comp_embedding i.succAboveEmb).vadd (v:= -(h i • n i))
    change AffineIndependent ℝ (fun j : Fin 7 => (-(h i • n i)) +ᵥ b (i.succAbove j)) at hh
    have hq : q = fun j : Fin 7 => (-(h i • n i)) +ᵥ b (i.succAbove j) := by
      funext j
      simp only [q,vadd_eq_add,sub_eq_add_neg]
      abel
    rwa [hq]
  refine ⟨i,σ,R,u' ∘ σ,hh i,hih,hR,by linarith only [hRR],hunit,?_⟩
  dsimp only
  refine ⟨fun j=>hup _ (Fin.succAbove_ne _ _),?_,?_,?_,?_,?_,hA.comp_embedding σ.toEmbedding⟩
  · intro j
    change u' (σ j)≤u' (σ 0)
    simpa only [σ,Equiv.swap_apply_left] using hk (σ j) (Finset.mem_univ _)
  · exact (Equiv.sum_comp σ u').trans hW
  · exact (Equiv.sum_comp σ (fun j=>u' j • q j)).trans hcenter
  · intro j
    rw [hRR]
    exact huR _ (Fin.succAbove_ne _ _)
  · intro j
    have hj := Fin.succAbove_ne i (σ j)
    have hb : b.coord i (b (i.succAbove (σ j)))=0 := b.coord_apply_ne hj.symm
    rw [hc] at hb
    have hzero := (mul_eq_zero.mp hb).resolve_left (hw i).ne'
    have hdot : ⟪n i,b (i.succAbove (σ j))⟫=h i := by
      have he : ⟪n i,b (i.succAbove (σ j))⟫/h i=1 := by linarith only [hzero]
      simpa only [one_mul] using (div_eq_iff (hh i).ne').1 he
    simp only [inner_sub_right,real_inner_smul_right,hunit,hdot,mul_one,sub_self]

/-- Pole normalization and the Gram entry from a squared edge length. -/
theorem seven_thin_facet_pole
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p₀ p n : E) {r R h : ℝ} (hr : 0<r) (hR : 0<R)
    (he : R^2+h^2=r^2) (hN : ⟪n,n⟫=1)
    (h0 : ‖p₀‖^2=R^2) (hp : ‖p‖^2=R^2) (hn : ⟪n,p₀⟫=0) :
    let a₀ := R⁻¹ • p₀
    let pole := r⁻¹ • (p₀+h • n)
    ⟪pole,pole⟫=1 ∧ ⟪pole,n⟫=h/r ∧
      pole=(R/r) • a₀+(h/r) • n ∧
      ⟪a₀,p⟫=((1-‖p₀-p‖^2)-(1-2*R^2))/(2*R) := by
  have hn' : ⟪p₀,n⟫=0 := by rwa [real_inner_comm]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      hn,hn',real_inner_self_eq_norm_sq p₀,h0,hN,mul_zero,zero_add,add_zero,mul_one]
    field_simp [hr.ne']
    nlinarith only [he]
  · simp only [inner_add_left,real_inner_smul_left,hn',hN,mul_one,zero_add,div_eq_mul_inv]
    ring
  · simp only [smul_add,smul_smul]
    match_scalars <;> field_simp [hr.ne',hR.ne'] <;> ring
  · rw [real_inner_smul_left,norm_sub_sq_real,h0,hp]
    field_simp [hR.ne']
    ring

#print axioms seven_thin_facet_pole
#print axioms seven_thin_nearest_chart
end OSP.Borsuk
