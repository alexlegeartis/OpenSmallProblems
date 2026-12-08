import PalCircumcontactOppositeEdge

namespace OSP.PalCircumcontact
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

theorem planarCross_sq_gram (h : Module.finrank ℝ F=2) (x y : F) :
    (planarCross h x y)^2=‖x‖^2*‖y‖^2-⟪x,y⟫_ℝ^2 := by
  have hint := (planarIso h).inner_map_map x y
  have hX := (planarIso h).norm_map x
  have hY := (planarIso h).norm_map y
  rw [←hint,←hX,←hY]
  unfold planarCross
  rw [sq_abs]
  let X := planarIso h x
  let Y := planarIso h y
  change (X 0*Y 1-X 1*Y 0)^2=‖X‖^2*‖Y‖^2-⟪X,Y⟫_ℝ^2
  simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,conj_trivial]
  ring

#print axioms planarCross_sq_gram
end
end OSP.PalCircumcontact
