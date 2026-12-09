import BorsukSevenThinRotation
open scoped RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thin_normalized_slack
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a n w p' : E) {r R h α ξ c d S u : ℝ}
    (hr : 0<r) (hR : 0<R) (hS : 0<S) (he : R^2+h^2=r^2)
    (hN : ⟪n,n⟫=1) (han : ⟪a,n⟫=0)
    (hwn : ⟪w,n⟫=0) (hpN : ⟪n,p'⟫=0)
    (hP : ⟪a,p'⟫=(d-(1-2*R^2))/(2*R))
    (hX : -c ≤ ⟪((R*α-h*ξ)/r) • a+((h*α+R*ξ)/r) • n+w,h • n+p'⟫)
    (hu : c-α*(1-2*r^2)/(2*r) ≤ S*u) :
    -max 0 (u+h/(2*r*R)*(ξ/S))-(α/(2*r*S)-h/(2*r*R)*(ξ/S))*d
       ≤ ⟪S⁻¹ • w,p'⟫ := by
  have hh := seven_thin_projected_slack a n w p' hr hR he hN han hwn hpN hP hX
  rw [real_inner_smul_left,←div_eq_inv_mul]
  apply (le_div_iff₀ hS).2
  have hM := mul_le_mul_of_nonneg_right (le_max_right 0 (u+h/(2*r*R)*(ξ/S))) hS.le
  have hE : (u+h/(2*r*R)*(ξ/S))*S = S*u+h*ξ/(2*r*R) := by
    field_simp [hr.ne',hR.ne',hS.ne'] <;> ring
  have hK : (α/(2*r*S)-h/(2*r*R)*(ξ/S))*S = α/(2*r)-h*ξ/(2*r*R) := by
    field_simp [hr.ne',hR.ne',hS.ne'] <;> ring
  rw [hE] at hM
  rw [sub_mul,neg_mul,mul_right_comm _ d S,hK]
  linarith only [hh,hu,hM]

theorem seven_thin_scaled_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) {S ξ : ℝ} (hS : 0<S) (hc : S^2=ξ^2+‖w‖^2) :
    ‖S⁻¹ • w‖^2=1-(ξ/S)^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS)]
  field_simp [hS.ne']
  nlinarith only [hc]

#print axioms seven_thin_normalized_slack
#print axioms seven_thin_scaled_norm
end OSP.Borsuk
