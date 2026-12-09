import BorsukSevenMiddlePairSupport
import BorsukEightHighEuclidean
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

noncomputable def radialHorizontal (e : E7) : E7 →ₗ[ℝ] E7 :=
  LinearMap.id - (LinearMap.lsmul ℝ E7).flip e ∘ₗ (innerSL ℝ e).toLinearMap

@[simp] theorem radialHorizontal_apply (e x : E7) :
    radialHorizontal e x=x-⟪e,x⟫ • e := rfl

theorem radial_horizontal_norm_sq {e x : E7} (he : ‖e‖=1) :
    ‖radialHorizontal e x‖^2+⟪e,x⟫^2=‖x‖^2 := by
  rw [radialHorizontal_apply,norm_sub_sq_real,real_inner_smul_right,real_inner_comm e x,
    norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  ring

theorem radial_horizontal_contract {e : E7} (he : ‖e‖=1) (x : E7) :
    ‖radialHorizontal e x‖≤‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [radial_horizontal_norm_sq (x:=x) he,sq_nonneg (⟪e,x⟫)]

theorem radial_horizontal_dist {e : E7} (he : ‖e‖=1) (x z : E7) :
    ‖x-z‖^2=(⟪e,x⟫-⟪e,z⟫)^2+‖radialHorizontal e x-radialHorizontal e z‖^2 := by
  have h := radial_horizontal_norm_sq (x:=x-z) he
  rw [map_sub,inner_sub_right] at h
  rw [←h,add_comm]

theorem radial_pole_chart (e : E7) (he : ‖e‖=1) :
    ∃ az : E7 → Fin 6 → ℝ,
      (∀ x,energy (az x)+⟪e,x⟫^2=‖x‖^2) ∧
      (∀ x z,sqDistance (az x) (az z)+(⟪e,x⟫-⟪e,z⟫)^2=‖x-z‖^2) := by
  obtain ⟨B,hB0⟩ := seven_one_axis he
  let az (x : E7) (i : Fin 6) := B.repr x i.succ
  have hh (x : E7) : B.repr x 0=⟪e,x⟫ := by rw [B.repr_apply_apply,hB0]
  have ha (x : E7) : energy (az x)+⟪e,x⟫^2=‖x‖^2 := by
    rw [←B.repr.norm_map x,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,hh]
    exact add_comm _ _
  refine ⟨az,ha,?_⟩
  intro x z
  rw [←ha (x-z),inner_sub_right]
  congr 1
  unfold sqDistance energy
  apply Finset.sum_congr rfl
  intro i _
  simp [az,PiLp.sub_apply]

#print axioms radial_pole_chart
#print axioms radial_horizontal_dist
end OSP.Borsuk
