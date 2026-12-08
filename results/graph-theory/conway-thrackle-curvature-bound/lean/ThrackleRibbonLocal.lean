import ThrackleRibbon

namespace OSP.Thrackle
namespace Ribbon
variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  {G : PlaneGraph V E} (R : Ribbon G F)

def rayVal (v : V) : ZMod (G.degree v) ↪ E :=
  R.rays v |>.toEmbedding |>.trans ⟨Subtype.val,Subtype.val_injective⟩

def sectorAt (v : V) (z : ZMod (G.degree v)) : R.Side :=
  R.corners.symm ⟨v,z⟩

theorem sectorAt_injective (v : V) : Function.Injective (R.sectorAt v) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (R.corners.symm.injective h)).2

theorem sectorAt_vertex (v : V) (z : ZMod (G.degree v)) :
    R.vertex (R.sectorAt v z).1 (R.sectorAt v z).2 = v := by
  rw [← R.corner_vertex]
  simp [sectorAt]

theorem sectorAt_edges (v : V) (z : ZMod (G.degree v)) :
    R.SecEdges (R.sectorAt v z) = {R.rayVal v z,R.rayVal v (z+1)} := by
  have h := R.corner_rays (R.sectorAt v z).1 (R.sectorAt v z).2
  have hh : R.corners (R.sectorAt v z) = ⟨v,z⟩ := by simp [sectorAt]
  change ((R.edge (R.sectorAt v z).1 ((R.sectorAt v z).2 - 1) =
    (R.rays (R.corners (R.sectorAt v z)).1 (R.corners (R.sectorAt v z)).2).val ∧
      R.edgeAt (R.sectorAt v z) =
        (R.rays (R.corners (R.sectorAt v z)).1 ((R.corners (R.sectorAt v z)).2+1)).val) ∨
    (R.edgeAt (R.sectorAt v z) =
      (R.rays (R.corners (R.sectorAt v z)).1 (R.corners (R.sectorAt v z)).2).val ∧
      R.edge (R.sectorAt v z).1 ((R.sectorAt v z).2-1) =
        (R.rays (R.corners (R.sectorAt v z)).1 ((R.corners (R.sectorAt v z)).2+1)).val)) at h
  rw [hh] at h
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · unfold SecEdges
    rw [h1,h2]
    rfl
  · unfold SecEdges
    rw [h1,h2]
    exact Finset.pair_comm _ _

theorem sectorIndex_exists (s : R.Side) (v : V) (h : R.vertex s.1 s.2 = v) :
    ∃ z, R.sectorAt v z = s := by
  have he : (R.corners s).1 = v := (R.corner_vertex s.1 s.2).trans h
  cases qeq : R.corners s with
  | mk w k =>
    rw [qeq] at he
    change w = v at he
    subst w
    exact ⟨k,R.corners.symm_apply_eq.mpr qeq.symm⟩

theorem vertex_incident_iff_ray (v : V) (e : E) :
    G.Incident v e ↔ ∃ x, R.rayVal v x = e := by
  constructor
  · intro he
    exact ⟨(R.rays v).symm ⟨e,he⟩,congrArg Subtype.val ((R.rays v).apply_symm_apply _)⟩
  · rintro ⟨x,rfl⟩
    exact (R.rays v x).property

theorem eq_edges_two_corners_degree_two (v : V) (s t : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v)
    (hst : s ≠ t) (hm : 2 ≤ G.degree v)
    (he : R.SecEdges s = R.SecEdges t) : G.degree v = 2 := by
  obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
  obtain ⟨j,rfl⟩ := R.sectorIndex_exists t v ht
  rw [R.sectorAt_edges,R.sectorAt_edges] at he
  have hOne : (1 : ZMod (G.degree v)) ≠ 0 := by
    intro h
    have hh : ((1 : ℕ) : ZMod (G.degree v)) = 0 := by simpa using h
    have hd := (ZMod.natCast_eq_zero_iff 1 (G.degree v)).mp hh
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hi : R.rayVal v i ≠ R.rayVal v (i+1) := by
    intro hh
    have hv := (R.rayVal v).injective hh
    apply hOne
    linear_combination -hv
  rcases ends_eq_iff_pair hi he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exfalso
    rw [(R.rayVal v).injective h1] at hst
    exact hst rfl
  · have h1 := (R.rayVal v).injective h1
    have h2 := (R.rayVal v).injective h2
    have hne : i ≠ j := fun h => hst (congrArg (R.sectorAt v) h)
    apply equal_other_ray_degree_two hm i (i+1) i j hne (Or.inl ⟨rfl,rfl⟩)
    exact Or.inr ⟨h1,h2⟩


theorem pair_sector_iff (v : V) (j : ZMod (G.degree v)) (e f : E)
    (hne : e ≠ f) :
    R.SecEdges (R.sectorAt v j) = {e,f} ↔
    ((e = R.rayVal v j ∧ f = R.rayVal v (j+1)) ∨
     (f = R.rayVal v j ∧ e = R.rayVal v (j+1))) := by
  rw [R.sectorAt_edges]
  constructor
  · intro hh
    exact ends_eq_iff_pair hne hh.symm
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

theorem actual_same_label_endpoint_degree_three (v : V) (s t u : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v)
    (hu : R.vertex u.1 u.2 = v) (hd : 3 ≤ G.degree v)
    (g a b : E) (hga : g ≠ a) (hgb : g ≠ b) (hab : a ≠ b)
    (hA : R.SecEdges s = {g,a}) (hB : R.SecEdges t = {g,b}) (hO : R.SecEdges u = {a,b}) :
    G.degree v = 3 := by
  obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
  obtain ⟨j,rfl⟩ := R.sectorIndex_exists t v ht
  obtain ⟨k,rfl⟩ := R.sectorIndex_exists u v hu
  exact common_gap_common_octagon_forces_degree_three hd (R.rayVal v) g a b i j k
    ((R.pair_sector_iff v i g a hga).mp hA)
    ((R.pair_sector_iff v j g b hgb).mp hB)
    ((R.pair_sector_iff v k a b hab).mp hO)

theorem third_ribbon_corner_at_degree_three (v : V) (s t : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v) (hd : G.degree v = 3)
    (hnt : s ≠ t)
    (g a b : E) (hga : g ≠ a) (hgb : g ≠ b)
    (hA : R.SecEdges s = {g,a}) (hB : R.SecEdges t = {g,b}) :
    ∃ u : R.Side, R.vertex u.1 u.2 = v ∧ R.SecEdges u = {a,b} := by
  obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
  obtain ⟨j,rfl⟩ := R.sectorIndex_exists t v ht
  let n := G.degree v
  let f : ZMod n ≃+* ZMod 3 := ZMod.ringEquivCongr hd
  have hf (x : ZMod n) : f (x+1) = f x+1 := by rw [map_add,map_one]
  obtain ⟨i₀,a₀,hgi,hai,hi⟩ : ∃ i₀ a₀ : ZMod n,
      g = R.rayVal v i₀ ∧ a = R.rayVal v a₀ ∧ SectorEnds i₀ a₀ i := by
    rcases (R.pair_sector_iff v i g a hga).mp hA with ⟨hg,ha⟩ | ⟨ha,hg⟩
    · exact ⟨i,i+1,hg,ha,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨i+1,i,hg,ha,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨j₀,b₀,hgj,hbj,hj⟩ : ∃ j₀ b₀ : ZMod n,
      g = R.rayVal v j₀ ∧ b = R.rayVal v b₀ ∧ SectorEnds j₀ b₀ j := by
    rcases (R.pair_sector_iff v j g b hgb).mp hB with ⟨hg,hb⟩ | ⟨hb,hg⟩
    · exact ⟨j,j+1,hg,hb,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨j+1,j,hg,hb,Or.inr ⟨rfl,rfl⟩⟩
  have hEq : i₀ = j₀ := (R.rayVal v).injective (hgi.symm.trans hgj)
  subst j₀
  have mapped (x y u : ZMod n) (hh : SectorEnds x y u) : SectorEnds (f x) (f y) (f u) := by
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨congrArg f h1,(congrArg f h2).trans (hf u)⟩
    · exact Or.inr ⟨congrArg f h1,(congrArg f h2).trans (hf u)⟩
  have hdij : f i ≠ f j := fun h => hnt (congrArg (R.sectorAt v) (f.injective h))
  obtain ⟨k,hk⟩ := third_sector_degree_three (f i₀) (f a₀) (f b₀) (f i) (f j)
    hdij (mapped _ _ _ hi) (mapped _ _ _ hj)
  let l := f.symm k
  have hl : f l = k := f.apply_symm_apply k
  have hp (z : ZMod n) (hx : f z = k+1) : z = l+1 := f.injective (by rw [hf,hl,hx])
  refine ⟨R.sectorAt v l,R.sectorAt_vertex v l,?_⟩
  rw [R.sectorAt_edges]
  rcases hk with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [hai,hbj,f.injective (h1.trans hl.symm),hp b₀ h2]
  · rw [hai,hbj,f.injective (h1.trans hl.symm),hp a₀ h2]
    exact Finset.pair_comm _ _


def nextSide (s : R.Side) : R.Side := ⟨s.1,s.2+1⟩
def prevSide (s : R.Side) : R.Side := ⟨s.1,s.2-1⟩

theorem prev_nextSide (s : R.Side) : R.prevSide (R.nextSide s) = s := by
  rcases s with ⟨f,k⟩
  exact congrArg (Sigma.mk f) (add_sub_cancel_right k (1 : ZMod (R.len f)))

theorem next_prevSide (s : R.Side) : R.nextSide (R.prevSide s) = s := by
  rcases s with ⟨f,k⟩
  exact congrArg (Sigma.mk f) (sub_add_cancel k (1 : ZMod (R.len f)))

theorem sector_edges_side_pair (s : R.Side) :
    R.SecEdges s = {R.edgeAt (R.prevSide s),R.edgeAt s} := rfl

theorem end_vertices_in_edge (s : R.Side) (v : V) :
    G.Incident v (R.edgeAt s) ↔
      R.vertex s.1 s.2 = v ∨ R.vertex (R.nextSide s).1 (R.nextSide s).2 = v := by
  rcases R.joins s.1 s.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · change G.left (R.edgeAt s) = v ∨ G.right (R.edgeAt s) = v ↔ _
    unfold edgeAt nextSide
    rw [h1,h2]
  · change G.left (R.edgeAt s) = v ∨ G.right (R.edgeAt s) = v ↔ _
    unfold edgeAt nextSide
    rw [h1,h2,or_comm]

theorem nextSide_vertex_ne (s : R.Side) :
    R.vertex s.1 s.2 ≠ R.vertex (R.nextSide s).1 (R.nextSide s).2 := by
  intro h
  apply G.noLoops (R.edgeAt s)
  rcases R.joins s.1 s.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact h1.trans (h.trans h2.symm)
  · exact h2.trans (h.symm.trans h1.symm)

theorem OtherSide_spec (s : R.Side) : R.edgeAt (R.other s) = R.edgeAt s :=
  (R.other_edge_fiber (R.other s) s).mpr (Or.inr rfl)

theorem corner_of_incident_side (s : R.Side) (v : V) (hv : G.Incident v (R.edgeAt s)) :
    ∃ c : R.Side, c.1 = s.1 ∧ R.vertex c.1 c.2 = v ∧ R.edgeAt s ∈ R.SecEdges c := by
  rcases (R.end_vertices_in_edge s v).mp hv with hp | hp
  · exact ⟨s,rfl,hp,by simp [R.sector_edges_side_pair]⟩
  · exact ⟨R.nextSide s,rfl,hp,by simp [R.sector_edges_side_pair,R.prev_nextSide]⟩

theorem corner_of_opposite_side (s : R.Side) (v : V) (hv : G.Incident v (R.edgeAt s)) :
    ∃ c : R.Side, c.1 = R.opposite s ∧ R.vertex c.1 c.2 = v ∧ R.edgeAt s ∈ R.SecEdges c := by
  obtain ⟨c,hc,he,hm⟩ := R.corner_of_incident_side (R.other s) v (by simpa [R.OtherSide_spec] using hv)
  exact ⟨c,hc,he,by simpa [R.OtherSide_spec] using hm⟩

theorem corner_sector_edges_ne (s : R.Side) (hm : 2 ≤ G.degree (R.vertex s.1 s.2)) :
    R.edgeAt (R.prevSide s) ≠ R.edgeAt s := by
  let v := R.vertex s.1 s.2
  obtain ⟨i,hi⟩ := R.sectorIndex_exists s v rfl
  have hn : (1 : ZMod (G.degree v)) ≠ 0 := by
    intro hh
    have h0 : ((1 : ℕ) : ZMod (G.degree v)) = 0 := by simpa using hh
    have hdiv := (ZMod.natCast_eq_zero_iff 1 (G.degree v)).mp h0
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    change 2 ≤ G.degree v at hm
    omega
  intro he
  have hx : (R.SecEdges s).card = 1 := by rw [R.sector_edges_side_pair,he]; simp
  rw [← hi,R.sectorAt_edges] at hx
  have ht : (R.rayVal v) i ≠ (R.rayVal v) (i+1) := by
    intro he
    have h' := (R.rayVal v).injective he
    apply hn
    linear_combination -h'
  simp [ht] at hx

theorem at_most_two_corners_along_edge (v : V) (e : E) (s t u : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v) (hu : R.vertex u.1 u.2 = v)
    (hS : e ∈ R.SecEdges s) (hT : e ∈ R.SecEdges t) (hU : e ∈ R.SecEdges u)
    (hn : s ≠ t) : u = s ∨ u = t := by
  obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
  obtain ⟨j,rfl⟩ := R.sectorIndex_exists t v ht
  obtain ⟨k,rfl⟩ := R.sectorIndex_exists u v hu
  rw [R.sectorAt_edges] at hS hT hU
  have hne : i ≠ j := fun h => hn (congrArg (R.sectorAt v) h)
  have eR : ∃ g, e = R.rayVal v g := by
    simpa using (Finset.mem_insert.mp hS).elim (fun hx => ⟨i,hx⟩)
      (fun hx => ⟨i+1,Finset.mem_singleton.mp hx⟩)
  obtain ⟨g,hg⟩ := eR
  have hr (a : ZMod (G.degree v)) (ha : e ∈ ({R.rayVal v a,R.rayVal v (a+1)} : Finset E)) :
      a = g ∨ a = g-1 := by
    rcases Finset.mem_insert.mp ha with ha | ha
    · exact Or.inl ((R.rayVal v).injective (ha.symm.trans hg))
    · have he := (R.rayVal v).injective ((Finset.mem_singleton.mp ha).symm.trans hg)
      exact Or.inr (by rw [←he]; ring)
  have hki : k = i ∨ k = j := by
    rcases hr i hS with hi | hi <;> rcases hr j hT with hj | hj <;>
      rcases hr k hU with hk | hk <;> simp_all
  exact hki.imp (congrArg (R.sectorAt v)) (congrArg (R.sectorAt v))


/-- Opposite faces at a common physical gap end agree when the degree is three
    and each next (run) edge borders the indicated nonregular face. -/
theorem degree_three_same_neighbor (v : V) (s t r₁ r₂ : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v)
    (h3 : G.degree v = 3)
    (hF : s.1 ≠ t.1)
    (g a b : E) (hga : g ≠ a) (hgb : g ≠ b)
    (hA : R.SecEdges s = {g,a}) (hB : R.SecEdges t = {g,b})
    (hr₁ : R.edgeAt r₁ = a) (hr₂ : R.edgeAt r₂ = b)
    (ho₁ : R.opposite r₁ ≠ s.1) (ho₂ : R.opposite r₂ ≠ t.1) :
    R.opposite r₁ = R.opposite r₂ := by
  have hst : s ≠ t := fun hh => hF (congrArg Sigma.fst hh)
  have hab : a ≠ b := by
    intro he
    have hdeg := R.eq_edges_two_corners_degree_two v s t hs ht hst (by omega) (by simpa [he,hB] using hA)
    omega
  obtain ⟨u,hu,hU⟩ := R.third_ribbon_corner_at_degree_three v s t hs ht h3 hst g a b hga hgb hA hB
  have hoa : G.Incident v a := by
    obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
    rcases (R.pair_sector_iff v i g a hga).mp hA with ⟨_,ha⟩ | ⟨ha,_⟩
    · exact (R.vertex_incident_iff_ray v a).mpr ⟨i+1,ha.symm⟩
    · exact (R.vertex_incident_iff_ray v a).mpr ⟨i,ha.symm⟩
  have hob : G.Incident v b := by
    obtain ⟨i,rfl⟩ := R.sectorIndex_exists t v ht
    rcases (R.pair_sector_iff v i g b hgb).mp hB with ⟨_,hb⟩ | ⟨hb,_⟩
    · exact (R.vertex_incident_iff_ray v b).mpr ⟨i+1,hb.symm⟩
    · exact (R.vertex_incident_iff_ray v b).mpr ⟨i,hb.symm⟩
  obtain ⟨w₁,hw₁,hv₁,he₁⟩ := R.corner_of_opposite_side r₁ v (by rwa [hr₁])
  obtain ⟨w₂,hw₂,hv₂,he₂⟩ := R.corner_of_opposite_side r₂ v (by rwa [hr₂])
  have hsu : s ≠ u := by
    intro hsu
    have hx : g ∈ R.SecEdges u := by rw [← hsu,hA]; simp
    simpa [hU,hga,hgb] using hx
  have htu : t ≠ u := by
    intro htu
    have hx : g ∈ R.SecEdges u := by rw [← htu,hB]; simp
    simpa [hU,hga,hgb] using hx
  have hh₁ := R.at_most_two_corners_along_edge v a s u w₁ hs hu hv₁
    (by simp [hA]) (by simp [hU]) (by rwa [hr₁] at he₁) hsu
  have hh₂ := R.at_most_two_corners_along_edge v b t u w₂ ht hu hv₂
    (by simp [hB]) (by simp [hU]) (by rwa [hr₂] at he₂) htu
  have h1 : w₁ = u := hh₁.resolve_left (fun h => ho₁ (hw₁.symm.trans (congrArg Sigma.fst h)))
  have h2 : w₂ = u := hh₂.resolve_left (fun h => ho₂ (hw₂.symm.trans (congrArg Sigma.fst h)))
  rw [←hw₁,←hw₂,h1,h2]

theorem same_simple_neighbor_degree_three (v : V) (s t r₁ r₂ : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v)
    (hmin : 2 ≤ G.degree v)
    (hst : s ≠ t)
    (g a b : E) (hga : g ≠ a) (hgb : g ≠ b)
    (hA : R.SecEdges s = {g,a}) (hB : R.SecEdges t = {g,b})
    (hr₁ : R.edgeAt r₁ = a) (hr₂ : R.edgeAt r₂ = b)
    (ha : G.Incident v a) (hb : G.Incident v b)
    (ho₁ : R.opposite r₁ ≠ s.1) (ho₂ : R.opposite r₂ ≠ t.1)
    (ho : R.opposite r₁ = R.opposite r₂)
    (hoSimple : Function.Injective (R.vertex (R.opposite r₁)))
    (hf : s.1 ≠ t.1) : G.degree v = 3 := by
  obtain ⟨w₁,hw₁,hv₁,he₁⟩ := R.corner_of_opposite_side r₁ v (by rwa [hr₁])
  obtain ⟨w₂,hw₂,hv₂,he₂⟩ := R.corner_of_opposite_side r₂ v (by rwa [hr₂])
  have hsame (c d : R.Side) (hc : c.1 = R.opposite r₁) (hd : d.1 = R.opposite r₁)
      (hv : R.vertex c.1 c.2 = R.vertex d.1 d.2) : c = d := by
    rcases c with ⟨f,k⟩
    rcases d with ⟨f',k'⟩
    simp only at hc hd hv
    subst f f'
    exact congrArg (Sigma.mk (R.opposite r₁)) (hoSimple hv)
  have hw : w₁ = w₂ := hsame w₁ w₂ hw₁ (hw₂.trans ho.symm) (hv₁.trans hv₂.symm)
  have hdis : a ≠ b := by
    intro hab
    have hC := R.at_most_two_corners_along_edge v a s t w₁ hs ht hv₁
      (by simp [hA]) (by simp [hB,hab]) (by rwa [hr₁] at he₁) hst
    rcases hC with hc | hc
    · exact ho₁ (hw₁.symm.trans (congrArg Sigma.fst hc))
    · exact ho₂ (hw₂.symm.trans (congrArg Sigma.fst (hw.symm.trans hc)))
  have hU : R.SecEdges w₁ = {a,b} := by
    obtain ⟨k,rfl⟩ := R.sectorIndex_exists w₁ v hv₁
    rw [R.sectorAt_edges] at he₁ ⊢
    rw [←hw,R.sectorAt_edges] at he₂
    rw [hr₁] at he₁
    rw [hr₂] at he₂
    rcases Finset.mem_insert.mp he₁ with he₁ | he₁ <;>
      rcases Finset.mem_insert.mp he₂ with he₂ | he₂
    · exact False.elim (hdis (he₁.trans he₂.symm))
    · rw [he₁,Finset.mem_singleton.mp he₂]
    · rw [Finset.mem_singleton.mp he₁,he₂]
      exact Finset.pair_comm _ _
    · exact False.elim (hdis ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm))
  have hd : 3 ≤ G.degree v := by
    have hini : ∀ e, e ∈ ({g,a,b} : Finset E) → G.Incident v e := by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
        rcases (R.pair_sector_iff v i e a hga).mp hA with ⟨hg,_⟩ | ⟨_,hg⟩
        · exact (R.vertex_incident_iff_ray v e).mpr ⟨i,hg.symm⟩
        · exact (R.vertex_incident_iff_ray v e).mpr ⟨i+1,hg.symm⟩
      · exact ha
      · exact hb
    have hh : ({g,a,b} : Finset E) ⊆ Finset.univ.filter (G.Incident v) := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hini e he⟩
    have he := Finset.card_le_card hh
    simpa [PlaneGraph.degree,hga,hgb,hdis] using he
  exact R.actual_same_label_endpoint_degree_three v s t w₁ hs ht hv₁ hd g a b hga hgb hdis hA hB hU

#print axioms degree_three_same_neighbor
#print axioms same_simple_neighbor_degree_three
#print axioms corner_of_opposite_side
#print axioms corner_sector_edges_ne
#print axioms at_most_two_corners_along_edge
#print axioms actual_same_label_endpoint_degree_three
#print axioms third_ribbon_corner_at_degree_three
#print axioms eq_edges_two_corners_degree_two
end Ribbon
end OSP.Thrackle
