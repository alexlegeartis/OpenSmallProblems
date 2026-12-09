import BorsukSevenThinChart
open scoped RealInnerProductSpace
namespace OSP.Borsuk

/-- A unit pole and a unit facet normal form a two-dimensional rotation
as soon as their normalized dot product is strictly smaller than one. -/
theorem seven_thin_rotation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (pole n : E) {r R h : ℝ} (hr : 0<r) (hR : 0<R) (he : R^2+h^2=r^2)
    (hp : ⟪pole,pole⟫=1) (hn : ⟪n,n⟫=1) (hd : ⟪pole,n⟫=h/r) :
    ∃ a e : E, ⟪a,a⟫=1 ∧ ⟪e,e⟫=1 ∧ ⟪a,n⟫=0 ∧ ⟪pole,e⟫=0 ∧
      pole=(R/r) • a+(h/r) • n ∧ e=(-h/r) • a+(R/r) • n ∧
      ∀ x : E, ∃ α ξ : ℝ, ∃ w : E,
        x=α • pole+ξ • e+w ∧ ⟪w,pole⟫=0 ∧ ⟪w,e⟫=0 ∧
        ⟪w,a⟫=0 ∧ ⟪w,n⟫=0 ∧
        x=((R*α-h*ξ)/r) • a+((h*α+R*ξ)/r) • n+w ∧
        ‖x‖^2=α^2+ξ^2+‖w‖^2 := by
  let a := (r/R) • pole-(h/R) • n
  let e := (-h/r) • a+(R/r) • n
  have hnA : ⟪a,n⟫=0 := by
    simp only [a,inner_sub_left,real_inner_smul_left,hn,hd,mul_one]
    field_simp [hr.ne',hR.ne'] <;> ring
  have hna : ⟪n,a⟫=0 := by simpa only [real_inner_comm] using hnA
  have hAa : ⟪a,a⟫=1 := by
    simp only [a,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hp,hn,hd,show ⟪n,pole⟫=h/r by rwa [real_inner_comm]]
    field_simp [hr.ne',hR.ne'] <;> nlinarith only [he]
  have hee : ⟪e,e⟫=1 := by
    simp only [e,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hAa,hn,hna,hnA,mul_zero,zero_add,add_zero,mul_one]
    field_simp [hr.ne']
    nlinarith only [he]
  have hP : pole=(R/r) • a+(h/r) • n := by
    simp only [a,smul_sub,smul_smul]
    have h₁ : (R/r)*(r/R)=1 := by field_simp
    have h₂ : (R/r)*(h/R)=h/r := by field_simp
    rw [h₁,h₂,one_smul,sub_add_cancel]
  have hPE : ⟪pole,e⟫=0 := by
    rw [hP]
    simp only [e,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hAa,hn,hna,hnA,mul_zero,zero_add,add_zero,mul_one]
    ring
  have heP : ⟪e,pole⟫=0 := by simpa only [real_inner_comm] using hPE
  have hA' : a=(R/r) • pole-(h/r) • e := by
    conv_rhs => rw [hP]
    simp only [e,smul_add,smul_smul]
    match_scalars
    all_goals field_simp [hr.ne',hR.ne'] <;> nlinarith only [he, congrArg (fun z : ℝ => h*z) he]
  have hN' : n=(h/r) • pole+(R/r) • e := by
    conv_rhs => rw [hP]
    simp only [e,smul_add,smul_smul]
    match_scalars
    all_goals field_simp [hr.ne',hR.ne'] <;> nlinarith only [he]
  refine ⟨a,e,hAa,hee,hnA,hPE,hP,rfl,?_⟩
  intro x
  let α := ⟪x,pole⟫
  let ξ := ⟪x,e⟫
  let w := x-(α • pole+ξ • e)
  have hx : x=α • pole+ξ • e+w := by dsimp [w]; abel
  have hwP : ⟪w,pole⟫=0 := by simp only [w,α,inner_sub_left,inner_add_left,real_inner_smul_left,hp,heP,mul_zero,mul_one,add_zero,sub_self]
  have hwE : ⟪w,e⟫=0 := by simp only [w,ξ,inner_sub_left,inner_add_left,real_inner_smul_left,hPE,hee,mul_zero,mul_one,zero_add,sub_self]
  have hwA : ⟪w,a⟫=0 := by
    rw [hA']
    simp [inner_sub_right,real_inner_smul_right,hwP,hwE]
  have hwn : ⟪w,n⟫=0 := by
    rw [hN']
    simp [inner_add_right,real_inner_smul_right,hwP,hwE]
  refine ⟨α,ξ,w,hx,hwP,hwE,hwA,hwn,?_,?_⟩
  · conv_lhs => rw [hx,hP]
    simp only [e,smul_add,smul_smul]
    module
    all_goals ring
  · conv_lhs => rw [hx]
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq w]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hp,hee,
      hwP,hwE,hPE,heP,show ⟪pole,w⟫=0 by rwa [real_inner_comm],show ⟪e,w⟫=0 by rwa [real_inner_comm],
      mul_zero,zero_add,add_zero,mul_one]
    ring

#print axioms seven_thin_rotation
end OSP.Borsuk
