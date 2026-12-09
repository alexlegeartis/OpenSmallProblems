import BorsukSevenThinThickRemaining
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

/-- Projection of the origin to a nearest facet has positive barycentric
coordinates at every other vertex. The projected vertices share a radius and
have the original pairwise distances. -/
theorem seven_nearest_facet_projection
    (b : AffineBasis (Fin 8) ℝ E7) (w h : Fin 8 → ℝ) (n : Fin 8 → E7) (i : Fin 8)
    (hw : ∀ j, 0 < w j) (hh : ∀ j, 0 < h j) (hmin : ∀ j, h i ≤ h j)
    (hn : ∀ j, ‖n j‖=1) (hn' : Function.Injective n)
    (hcoord : ∀ j x, b.coord j x=w j*(1-⟪n j,x⟫/h j))
    {r : ℝ} (hball : ∀ j, ‖b j‖=r) :
    ∃ v : Fin 8 → ℝ,
      v i=0 ∧ (∀ j, j≠i → 0<v j) ∧ (∑ j,v j=1) ∧
      (∑ j,v j • (b j-h i • n i)=0) ∧
      (∀ j,j≠i → ‖b j-h i • n i‖^2=r^2-(h i)^2) ∧
      (∀ j k, ‖(b j-h i • n i)-(b k-h i • n i)‖=‖b j-b k‖) := by
  let y : E7 := h i • n i
  let v := fun j => b.coord j y
  have hvi : v i=0 := by
    dsimp [v,y]
    rw [hcoord,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    field_simp [(hh i).ne']
    <;> ring
  have hvp (j : Fin 8) (hj : j≠i) : 0<v j := by
    have hneq : n j - n i ≠ 0 := sub_ne_zero.mpr (fun e=>hj (hn' e))
    have hpos : 0 < ‖n j-n i‖ := norm_pos_iff.mpr hneq
    have hlt : ⟪n j,n i⟫ < 1 := by
      have hx := norm_sub_sq_real (n j) (n i)
      rw [hn,hn] at hx
      nlinarith only [hx,sq_pos_of_pos hpos]
    have hlt' : h i*⟪n j,n i⟫ < h j := by
      exact (mul_lt_mul_of_pos_left hlt (hh i)).trans_le (by simpa using hmin j)
    dsimp [v,y]
    rw [hcoord,real_inner_smul_right]
    exact mul_pos (hw j) (sub_pos.mpr ((div_lt_one (hh j)).2 hlt'))
  have hvW : ∑ j,v j=1 := b.sum_coord_apply_eq_one y
  have hvY : ∑ j,v j • b j = y := b.linear_combination_coord_eq_self y
  have hv0 : ∑ j,v j • (b j-y)=0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hvY,hvW,one_smul,sub_self]
  refine ⟨v,hvi,hvp,hvW,hv0,?_,?_⟩
  · intro j hj
    have hz : b.coord i (b j)=0 := b.coord_apply_ne hj.symm
    rw [hcoord] at hz
    have hz' : 1-⟪n i,b j⟫/h i=0 := (mul_eq_zero.mp hz).resolve_left (hw i).ne'
    have hplane : ⟪n i,b j⟫=h i := by
      have h := (div_eq_iff (hh i).ne').1 (show ⟪n i,b j⟫/h i=1 by linarith only [hz'])
      simpa using h
    rw [norm_sub_sq_real,hball,real_inner_smul_right,real_inner_comm (n i) (b j),hplane,
      norm_smul,Real.norm_eq_abs,abs_of_pos (hh i),hn,mul_one]
    ring
  · intro j k
    rw [sub_sub_sub_cancel_right]

#print axioms seven_nearest_facet_projection
end OSP.Borsuk
