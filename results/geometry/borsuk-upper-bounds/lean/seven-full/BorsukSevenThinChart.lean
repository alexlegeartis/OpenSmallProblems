import BorsukSevenThinProjection
open scoped RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thin_offset_identity {r R h α ξ c : ℝ}
    (hr : 0<r) (hR : 0<R) (he : R^2+h^2=r^2) :
    c+h*((h*α+R*ξ)/r)-((R*α-h*ξ)/r)*(1-2*R^2)/(2*R)
      = c-α*(1-2*r^2)/(2*r)+h*ξ/(2*r*R) := by
  field_simp [hr.ne',hR.ne']
  linear_combination 2*R*α*he

/-- After rotation into the thin facet, the radial parameter and height
shift enter the slack only through the two stated linear corrections. -/
theorem seven_thin_projected_slack
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a n w p' : E) {r R h α ξ c d : ℝ}
    (hr : 0<r) (hR : 0<R) (he : R^2+h^2=r^2)
    (hN : ⟪n,n⟫=1) (han : ⟪a,n⟫=0)
    (hwn : ⟪w,n⟫=0) (hpN : ⟪n,p'⟫=0)
    (hP : ⟪a,p'⟫=(d-(1-2*R^2))/(2*R))
    (hX : -c ≤ ⟪((R*α-h*ξ)/r) • a+((h*α+R*ξ)/r) • n+w,h • n+p'⟫) :
    -(c-α*(1-2*r^2)/(2*r)+h*ξ/(2*r*R))
        - (α/(2*r)-h*ξ/(2*r*R))*d ≤ ⟪w,p'⟫ := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hN,han,hwn,hpN,hP,mul_zero,zero_add,add_zero,mul_one] at hX
  have hE := seven_thin_offset_identity (α:=α) (ξ:=ξ) (c:=c) hr hR he
  have h₂ : ((R*α-h*ξ)/r)*(1/(2*R))=α/(2*r)-h*ξ/(2*r*R) := by
    field_simp [hr.ne',hR.ne']
  have hh : ((R*α-h*ξ)/r)*((d-(1-2*R^2))/(2*R)) =
      (α/(2*r)-h*ξ/(2*r*R))*d - ((R*α-h*ξ)/r)*(1-2*R^2)/(2*R) := by
    rw [←h₂]
    ring
  rw [hh] at hX
  linarith only [hX,hE]

#print axioms seven_thin_offset_identity
#print axioms seven_thin_projected_slack
end OSP.Borsuk
