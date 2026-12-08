import PachCircleMeasure
namespace OSP.Pach
open Real Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
local instance period_pos_upper : Fact (0<2*π) := ⟨by positivity⟩

lemma chord_swap_last {a x p : Plane} (ha : a≠p) (h : chordLine a x p) :
    chordLine a p x := by
  obtain ⟨t,h₁,h₂⟩ := h
  have ht : t≠0 := by
    intro ht
    subst t
    exact ha (Prod.ext (by simpa using h₁.symm) (by simpa using h₂.symm))
  refine ⟨1/t, ?_, ?_⟩
  · rw [h₁]
    field_simp [ht]
    ring
  · rw [h₂]
    field_simp [ht]
    ring

lemma line_circle_finite (a p : Plane) (ha : unitSite a) (hne : a≠p) :
    {x : AngCircle | chordLine a p (circleSite x)}.Finite := by
  classical
  by_cases h : ∃ x : AngCircle, circleSite x≠a ∧ chordLine a p (circleSite x)
  · obtain ⟨y,hy,⟨t,h₁,h₂⟩⟩ := h
    have ht : t≠0 := by
      intro ht
      subst t
      exact hy (Prod.ext (by simpa using h₁) (by simpa using h₂))
    have hsub : {x : AngCircle | chordLine a p (circleSite x)} ⊆
        circleSite ⁻¹' ({a,circleSite y} : Set Plane) := by
      intro x hx
      obtain ⟨s,hs₁,hs₂⟩ := hx
      have hline : chordLine a (circleSite y) (circleSite x) := by
        refine ⟨s/t,?_,?_⟩
        · rw [h₁,hs₁]
          field_simp [ht] <;> ring
        · rw [h₂,hs₂]
          field_simp [ht] <;> ring
      exact Set.mem_insert_iff.mpr ((chordLine_unit_eq ha (circleSite_unit y)
        (circleSite_unit x) hy.symm hline).imp_right Set.mem_singleton_iff.mpr)
    exact ((Set.finite_singleton (circleSite y)).insert a |>.preimage circleSite_injective.injOn).subset hsub
  · have hsub : {x : AngCircle | chordLine a p (circleSite x)} ⊆ circleSite ⁻¹' {a} := by
      intro x hx
      exact Set.mem_singleton_iff.mpr (by by_contra! hn; exact h ⟨x,hn,hx⟩)
    exact ((Set.finite_singleton a).preimage circleSite_injective.injOn).subset hsub

def avoidSites (p : Plane) (F : Finset AngCircle) : Set AngCircle :=
    (circleSite ⁻¹' {p}) ∪ ⋃ x ∈ F, {y | chordLine (circleSite x) p (circleSite y)}

lemma avoidSites_finite (p : Plane) (F : Finset AngCircle)
    (h : ∀ x∈F, circleSite x≠p) : (avoidSites p F).Finite := by
  unfold avoidSites
  exact ((Set.finite_singleton p).preimage circleSite_injective.injOn).union
    (Set.Finite.biUnion F.finite_toSet (fun x hx => line_circle_finite _ _ (circleSite_unit x) (h x hx)))

lemma outside_avoidSites {p : Plane} {F : Finset AngCircle} {x y : AngCircle}
    (hx : x∈F) (hx' : circleSite x≠p) (hy : y∉avoidSites p F) :
    circleSite y≠p ∧ circleSite x≠circleSite y ∧ ¬chordLine (circleSite x) (circleSite y) p := by
  have hb : ¬chordLine (circleSite x) p (circleSite y) := by
    intro h
    exact hy (Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,h⟩⟩))
  refine ⟨fun h => hy (Or.inl h),?_,fun h => hb (chord_swap_last hx' h)⟩
  intro he
  apply hb
  refine ⟨0,?_,?_⟩ <;> simp [he]

local instance volume_circle_null_singletons : NullSingletonClass (volume : Measure AngCircle) where
  measure_singleton x := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp [min_eq_right (show (0:ℝ)≤2*π by positivity)]

lemma choose_witness_set (p : Plane) (F : Finset AngCircle) (S : Set AngCircle)
    (hS : ENNReal.ofReal (π/3)<volume S) (hF : ∀ x∈F, circleSite x≠p) :
    ∃ G : Finset AngCircle, (↑G : Set AngCircle) ⊆ S \ avoidSites p F ∧
      ¬∃ c : AngCircle, ∀ z∈G, z∈closedBall c (π/6) := by
  have hnull : volume (avoidSites p F)=0 := (avoidSites_finite p F hF).measure_zero _
  apply not_ball_finite
  rwa [measure_sdiff_null hnull]

lemma witness_ne_empty {F : Finset AngCircle}
    (h : ¬∃ c : AngCircle, ∀ z∈F, z∈closedBall c (π/6)) : F.Nonempty := by
  by_contra! hn
  exact h ⟨0,by simp [hn]⟩

theorem circle_uniform_closed_upper (p : Plane) (A B C : Set AngCircle)
    (h : ∀ a∈A, ∀ b∈B, ∀ c∈C, ClosedPin p (circleSite a) (circleSite b) (circleSite c)) :
    volume A≤ENNReal.ofReal (π/3) ∨ volume B≤ENNReal.ofReal (π/3) ∨ volume C≤ENNReal.ofReal (π/3) := by
  classical
  by_contra! hh
  obtain ⟨hA,hB,hC⟩ := hh
  obtain ⟨a,ha,hna⟩ := choose_witness_set p ∅ A hA (by simp)
  have ha' (x : AngCircle) (hx : x∈a) : circleSite x≠p :=
    fun hh => (ha hx).2 (Or.inl hh)
  obtain ⟨b,hb,hnb⟩ := choose_witness_set p a B hB ha'
  have hb' (x : AngCircle) (hx : x∈b) : circleSite x≠p :=
    fun hh => (hb hx).2 (Or.inl hh)
  obtain ⟨c,hc,hnc⟩ := choose_witness_set p (a∪b) C hC (by
    intro x hx; exact (Finset.mem_union.mp hx).elim (ha' x) (hb' x))
  have hab (x : AngCircle) (hx : x∈a) (y : AngCircle) (hy : y∈b) :=
    outside_avoidSites hx (ha' x hx) (hb hy).2
  have hac (x : AngCircle) (hx : x∈a) (y : AngCircle) (hy : y∈c) :=
    outside_avoidSites (Finset.mem_union_left b hx) (ha' x hx) (hc hy).2
  have hbc (x : AngCircle) (hx : x∈b) (y : AngCircle) (hy : y∈c) :=
    outside_avoidSites (Finset.mem_union_right a hx) (hb' x hx) (hc hy).2
  have imDisj (F G : Finset AngCircle)
      (hh : ∀ x∈F, ∀ y∈G, circleSite x≠circleSite y) :
      Disjoint (F.image circleSite) (G.image circleSite) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hz'
    exact hh x hx y hy e.symm
  have pstrict : ∀ x∈a.image circleSite, ∀ y∈b.image circleSite, ∀ z∈c.image circleSite,
    StrictPin p x y z := by
    intro x hx y hy z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    by_contra! hnot
    have hclosed := h u (ha hu).1 v (hb hv).1 w (hc hw).1
    rcases closed_nonstrict_chord hclosed
      hnot with e|e|e
    · exact (hab u hu v hv).2.2 e
    · exact (hac u hu w hw).2.2 e
    · exact (hbc v hv w hw).2.2 e
  have hd := strict_three_short p (a.image circleSite) (b.image circleSite) (c.image circleSite)
    ((witness_ne_empty hna).image _) ((witness_ne_empty hnb).image _) ((witness_ne_empty hnc).image _)
    (by
      intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · rcases Finset.mem_union.mp hz with hz|hz
        · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz; exact circleSite_unit x
        · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz; exact circleSite_unit x
      · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz; exact circleSite_unit x)
    (imDisj a b (fun x hx y hy => (hab x hx y hy).2.1))
    (imDisj a c (fun x hx y hy => (hac x hx y hy).2.1))
    (imDisj b c (fun x hx y hy => (hbc x hx y hy).2.1)) pstrict
  rcases hd with h|h|h
  · exact hna (short_arc_circle_ball h)
  · exact hnb (short_arc_circle_ball h)
  · exact hnc (short_arc_circle_ball h)
#print axioms circle_uniform_closed_upper
end
end OSP.Pach
