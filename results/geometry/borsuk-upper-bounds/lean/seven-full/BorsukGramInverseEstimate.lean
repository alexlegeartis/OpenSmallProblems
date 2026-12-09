import BorsukEightGramNorm
open scoped RealInnerProductSpace
namespace OSP.Borsuk

/-- Second resolvent estimate without a matrix inverse. If z = (I+D)a,
the nonnegative remainder is the (I+D)-energy of a-z. -/
theorem gram_inverse_second_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) {τ : ℝ} (hτ : 0≤τ) (hτ' : τ<1)
    (hsD : ∀ x y, ⟪D x,y⟫=⟪x,D y⟫)
    (hD : ∀ x, ‖D x‖≤τ*‖x‖) (a z : E) (hz : z=a+D a) :
    ⟪a,z⟫≤(1+τ^2/(1-τ))*‖z‖^2-⟪z,D z⟫ := by
  let v := a-z
  have ha : a=z+v := by simp [v,add_sub_cancel]
  have hv : v+D v= - D z := by
    dsimp [v]
    rw [map_sub]
    nth_rw 1 [hz]
    abel
  have hcoer : (1-τ)*‖v‖^2≤⟪v,v+D v⟫ := by
    have hh := real_inner_le_norm v (-D v)
    have hu := mul_le_mul_of_nonneg_left (hD v) (norm_nonneg v)
    rw [inner_neg_right,norm_neg] at hh
    rw [inner_add_right,real_inner_self_eq_norm_sq]
    nlinarith only [hh,hu]
  have hupper : ⟪v,v+D v⟫≤‖v‖*(τ*‖z‖) := by
    rw [hv]
    have hh := real_inner_le_norm v (-D z)
    rw [norm_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hD z) (norm_nonneg v))
  have hvnorm : ‖v‖≤ τ*‖z‖/(1-τ) := by
    by_cases hzero : ‖v‖=0
    · rw [hzero]
      positivity
    · have hpos := lt_of_le_of_ne (norm_nonneg _) (fun h => hzero h.symm)
      apply (le_div_iff₀ (sub_pos.mpr hτ')).2
      apply le_of_mul_le_mul_right _ hpos
      nlinarith only [hcoer.trans hupper]
  have he : ⟪v,v+D v⟫≤(τ^2/(1-τ))*‖z‖^2 := by
    calc
      _ ≤ ‖v‖*(τ*‖z‖) := hupper
      _ ≤ (τ*‖z‖/(1-τ))*(τ*‖z‖) :=
        mul_le_mul_of_nonneg_right hvnorm (by positivity)
      _ = _ := by ring
  have hsplit : ⟪a,z⟫=‖z‖^2-⟪z,D z⟫+⟪v,v+D v⟫ := by
    rw [ha,inner_add_left,real_inner_self_eq_norm_sq]
    have hvz : ⟪v,z⟫+⟪z,D z⟫=⟪v,v+D v⟫ := by
      have h := congrArg (fun x => ⟪z,x⟫) hv
      rw [inner_add_right,inner_neg_right,←hsD] at h
      rw [hv,inner_neg_right]
      rw [real_inner_comm v z,real_inner_comm v (D z)] at h
      linarith only [h]
    linarith only [hvz]
  rw [hsplit]
  nlinarith only [he]

#print axioms gram_inverse_second_bound
end OSP.Borsuk
