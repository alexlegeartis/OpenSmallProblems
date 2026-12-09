import BorsukSevenRadialChart
import BorsukSevenTwoAxes

open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk
theorem thin_oriented_pole_chart (e f : E7) (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0) :
    ∃ az : E7 → Fin 6 → ℝ,
      (∀ x,az x 0=⟪f,x⟫) ∧
      (∀ x,energy (az x)=‖radialHorizontal e x‖^2) ∧
      (∀ x,energy (az x)+⟪e,x⟫^2=‖x‖^2) ∧
      (∀ x z,sqDistance (az x) (az z)+(⟪e,x⟫-⟪e,z⟫)^2=‖x-z‖^2) := by
  obtain ⟨B,hB0,hB1⟩ := seven_two_axes he hf hef
  let az (x : E7) (i : Fin 6) := B.repr x i.succ
  have hh (x : E7) : B.repr x 0=⟪e,x⟫ := by rw [B.repr_apply_apply,hB0]
  have ha (x : E7) : energy (az x)+⟪e,x⟫^2=‖x‖^2 := by
    rw [←B.repr.norm_map x,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,hh]
    exact add_comm _ _
  have hfirst (x : E7) : az x 0=⟪f,x⟫ := by
    change B.repr x 1=_
    rw [B.repr_apply_apply,hB1]
  have henergy (x : E7) : energy (az x)=‖radialHorizontal e x‖^2 := by
    linarith only [ha x,radial_horizontal_norm_sq (x:=x) he]
  refine ⟨az,hfirst,henergy,ha,?_⟩
  intro x z
  rw [←ha (x-z),inner_sub_right]
  congr 1
  unfold sqDistance energy
  apply Finset.sum_congr rfl
  intro i _
  simp [az,PiLp.sub_apply]

#print axioms thin_oriented_pole_chart
end OSP.Borsuk
