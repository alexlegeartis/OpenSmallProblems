import BarkerOrbit

open Set Function
namespace OSP.Barker
namespace LiftPair
variable (P : LiftPair)

theorem gap_at {x : ℝ} (hne : P.F x ≠ P.G x) : ∃ a b, P.IsGap a b ∧ x ∈ Ioo a b := by
  obtain ⟨z,hz⟩ := P.coincidence_nonempty
  obtain ⟨k,hk⟩ := fundamental P.T P.T_pos (x-z)
  let l := z+k*P.T
  let u := z+(k+1:ℤ)*P.T
  have hl : P.F l = P.G l := by simp [l,P.translate_F,P.translate_G,hz]
  have hu : P.F u = P.G u := by simp only [u,P.translate_F,P.translate_G,hz]
  have hxl : l ≤ x := by linarith [hk.1]
  have hxu : x < u := by
    dsimp [u]
    push_cast
    linarith [hk.2]
  let Z := {z | P.F z = P.G z}
  have hZ : IsClosed Z := isClosed_eq P.continuous_F P.continuous_G
  obtain ⟨a,ha,hma⟩ := (isCompact_Icc.inter_right hZ).exists_isMaxOn
    (show (Icc l x ∩ Z).Nonempty from ⟨l,⟨le_rfl,hxl⟩,hl⟩) continuous_id.continuousOn
  obtain ⟨b,hb,hmb⟩ := (isCompact_Icc.inter_right hZ).exists_isMinOn
    (show (Icc x u ∩ Z).Nonempty from ⟨u,⟨hxu.le,le_rfl⟩,hu⟩) continuous_id.continuousOn
  have hax : a < x := ha.1.2.lt_of_ne (by rintro rfl; exact hne ha.2)
  have hxb : x < b := hb.1.1.lt_of_ne (by rintro rfl; exact hne hb.2)
  refine ⟨a,b,⟨hax.trans hxb,ha.2,hb.2,?_⟩,hax,hxb⟩
  intro y hy he
  by_cases hyx : y ≤ x
  · exact hy.1.not_ge (hma ⟨⟨ha.1.1.trans hy.1.le,hyx⟩,he⟩)
  · exact hy.2.not_ge (hmb ⟨⟨le_of_not_ge hyx,hy.2.le.trans hb.1.2⟩,he⟩)

theorem inv_invariant {x : ℝ} (h : P.F x = P.G x) :
    P.F (P.F.symm x) = P.G (P.F.symm x) := by
  rw [P.F.apply_symm_apply,(P.eq_iff_inv x).mp h,P.G.apply_symm_apply]

#print axioms gap_at
end LiftPair
end OSP.Barker
