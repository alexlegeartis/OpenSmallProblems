import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OSP.PalCircumcontact
open scoped InnerProductSpace
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem ball_cross_two_faces (u v x : F) (hu : ‖u‖=1) (hv : ‖v‖=1) (hδ : ⟪u,v⟫_ℝ≤0)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hx : p≤⟪u,x⟫_ℝ) (hy : q≤⟪v,x⟫_ℝ) :
    ∃ z : F, ⟪u,z⟫_ℝ=p ∧ ⟪v,z⟫_ℝ=q ∧ ‖z‖≤‖x‖ := by
  let δ := ⟪u,v⟫_ℝ
  have hδ' : -1≤δ := by
    have H := abs_real_inner_le_norm u v
    rw [hu,hv,mul_one] at H
    exact (abs_le.mp H).1
  have hn : -1<δ := by
    apply lt_of_le_of_ne hδ'
    intro h
    have hh : ‖u+v‖^2=0 := by
      rw [norm_add_sq_real,hu,hv]
      change (1:ℝ)^2+2*δ+1^2=0
      rw [←h]
      norm_num
    have hz : u+v=0 := by simpa using hh
    have hzero : ⟪u+v,x⟫_ℝ=0 := by rw [hz,inner_zero_left]
    rw [inner_add_left] at hzero
    linarith only [hx,hy,hp,hq,hzero]
  have hd : 0<1-δ^2 := by
    have hh := mul_pos (show 0<1+δ by linarith) (show 0<1-δ by linarith)
    nlinarith only [hh]
  let a := (p-δ*q)/(1-δ^2)
  let b := (q-δ*p)/(1-δ^2)
  have ha : 0≤a := div_nonneg (by nlinarith only [hp,mul_nonpos_of_nonpos_of_nonneg hδ hq.le]) hd.le
  have hb : 0≤b := div_nonneg (by nlinarith only [hq,mul_nonpos_of_nonpos_of_nonneg hδ hp.le]) hd.le
  let z := a • u + b • v
  have hzu : ⟪u,z⟫_ℝ=p := by
    rw [show z=a • u+b • v from rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    change a+b*δ=p
    dsimp [a,b]
    field_simp
    ring
  have hzv : ⟪v,z⟫_ℝ=q := by
    rw [show z=a • u+b • v from rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,real_inner_comm u v]
    change a*δ+b=q
    dsimp [a,b]
    field_simp
    ring
  have hsc : ⟪z,z⟫_ℝ ≤ ⟪z,x⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    conv_lhs => rw [show z=a • u+b • v from rfl]; rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    conv_rhs => rw [show z=a • u+b • v from rfl]; rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    rw [hzu,hzv]
    linarith only [h1,h2]
  have hs := hsc.trans (real_inner_le_norm z x)
  rw [real_inner_self_eq_norm_sq] at hs
  refine ⟨z,hzu,hzv,?_⟩
  by_cases hh : ‖z‖=0
  · simp [hh]
  · apply le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hh))
    nlinarith only [hs]

#print axioms ball_cross_two_faces
end
end OSP.PalCircumcontact
