import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace
namespace OSP.Borsuk
abbrev TwoAxesE := EuclideanSpace ℝ (Fin 7)

theorem seven_two_axes {e f : TwoAxesE} (he : ‖e‖=1) (hf : ‖f‖=1)
    (hef : ⟪e,f⟫_ℝ =0) :
    ∃ B : OrthonormalBasis (Fin 7) ℝ TwoAxesE, B 0=e ∧ B 1=f := by
  let v : Fin 7 → TwoAxesE := fun j => if j=0 then e else f
  let s : Set (Fin 7) := {0,1}
  have horth : Orthonormal ℝ (s.domRestrict v) := by
    refine (orthonormal_iff_ite).2 ?_
    intro i j
    have hi : i.val=0 ∨ i.val=1 := (Set.mem_insert_iff.mp i.property).imp id Set.mem_singleton_iff.mp
    have hj : j.val=0 ∨ j.val=1 := (Set.mem_insert_iff.mp j.property).imp id Set.mem_singleton_iff.mp
    have hfe : ⟪f,e⟫_ℝ =0 := real_inner_comm f e ▸ hef
    have hselfe : ⟪e,e⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,he]; norm_num
    have hselff : ⟪f,f⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq,hf]; norm_num
    rcases hi with hi|hi <;> rcases hj with hj|hj
    all_goals simp [Set.domRestrict, v, hi, hj, he, hf, hfe, hef, Subtype.ext_iff]
  have hdim : Module.finrank ℝ TwoAxesE=Fintype.card (Fin 7) := by simp [TwoAxesE]
  obtain ⟨B,hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨B,by simpa [v] using hB 0 (by simp [s]),by simpa [v] using hB 1 (by simp [s])⟩

#print axioms seven_two_axes
end OSP.Borsuk
