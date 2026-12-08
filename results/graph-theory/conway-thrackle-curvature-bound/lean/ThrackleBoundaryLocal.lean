import ThrackleClosed
import ThrackleOctagon

namespace OSP.Thrackle
namespace Ribbon
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

theorem corner_of_occurrence_at {s t : R.Side}
    (h : s = t ∨ s = R.prevSide t) : R.edgeAt s ∈ R.SecEdges t := by
  rw [R.sector_edges_side_pair]
  rcases h with rfl | rfl <;> simp

theorem degree_two_other_sides_same_face (s : R.Side)
    (h2 : G.degree (R.vertex s.1 s.2) = 2)
    (hOther : R.opposite (R.prevSide s) ≠ s.1 ∧ R.opposite s ≠ s.1) :
    R.opposite (R.prevSide s) = R.opposite s := by
  let v := R.vertex s.1 s.2
  obtain ⟨u,hu,hU,_⟩ := R.corner_of_opposite_side (R.prevSide s) v
    (secEdge_incident (corner_of_occurrence_at (Or.inr rfl)))
  obtain ⟨w,hw,hW,_⟩ := R.corner_of_opposite_side s v
    (secEdge_incident (corner_of_occurrence_at (Or.inl rfl)))
  have hen : u = w := by
    obtain ⟨i,hi⟩ := R.sectorIndex_exists s v rfl
    obtain ⟨j,hj⟩ := R.sectorIndex_exists u v hU
    obtain ⟨k,hk⟩ := R.sectorIndex_exists w v hW
    let f : ZMod (G.degree v) ≃+* ZMod 2 := ZMod.ringEquivCongr h2
    have hI : f i ≠ f j := by
      intro he
      have hEq := f.injective he
      have hf : s = u := hi.symm.trans ((congrArg (R.sectorAt v) hEq).trans hj)
      exact hOther.1 (hu.symm.trans (congrArg Sigma.fst hf).symm)
    have hJ : f i ≠ f k := by
      intro he
      have hEq := f.injective he
      have hf : s = w := hi.symm.trans ((congrArg (R.sectorAt v) hEq).trans hk)
      exact hOther.2 (hw.symm.trans (congrArg Sigma.fst hf).symm)
    have hfin : ∀ i j k : ZMod 2, i ≠ j → i ≠ k → j = k := by decide
    exact hj.symm.trans ((congrArg (R.sectorAt v) (f.injective (hfin _ _ _ hI hJ))).trans hk)
  exact hu.symm.trans ((congrArg Sigma.fst hen).trans hw)

/-- At degree two the two sectors have the same unordered pair of incident rays. -/
theorem degree_two_sectors_have_same_rays (s t : R.Side) (v : V)
    (h2 : G.degree v = 2) (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v) :
    R.SecEdges s = R.SecEdges t := by
  have he (c : R.Side) (hc : R.vertex c.1 c.2 = v) :
      R.SecEdges c = Finset.univ.filter (G.Incident v) := by
    apply Finset.Subset.antisymm
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ▸ secEdge_incident he⟩
    · intro e he
      exact ChartSystem.all_incident_if_sector_degree_two (R := R) c
        (by rwa [hc]) (hc.symm ▸ (Finset.mem_filter.mp he).2)
  exact (he s hs).trans (he t ht).symm

namespace ChartSystem
variable (P : R.ChartSystem T)

def gapOpposite (s : Dart T) : F := R.opposite (P.gap s 0)

theorem both_gap_edges_same_opposite (hsimpleEdges : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (hd : G.degree (P.gapMiddle s) = 2) :
    R.opposite (P.gap s 1) = P.gapOpposite s := by
  have hprev : R.prevSide (P.gap s 1) = P.gap s 0 := by rw [←P.gap_next,R.prev_nextSide]
  have hn (i : Fin 2) : R.opposite (P.gap s i) ≠ (P.gap s 1).1 := by
    intro h
    have hh := R.other_edge_fiber (R.other (P.gap s i)) (P.gap s i)
    have hX : R.other (P.gap s i) = P.gap s i := by
      rcases hs : R.other (P.gap s i) with ⟨f,k⟩
      unfold Ribbon.opposite at h
      rw [hs] at h
      change f = P.1 s.1 at h
      subst f
      have he := R.OtherSide_spec (P.gap s i)
      rw [hs] at he
      have eq := hsimpleEdges s.1 he
      exact congrArg (Sigma.mk (P.1 s.1)) eq
    exact R.other_fixed_free _ hX
  have h := R.degree_two_other_sides_same_face (P.gap s 1) hd
    ⟨by rw [hprev]; exact hn 0, hn 1⟩
  exact h.symm.trans (congrArg R.opposite hprev)

theorem no_gap_opposite_octagon (s : Dart T) : ¬R.IsOctagon (P.gapOpposite s) :=
  (P.2 s.1).gap_no_oct s.2 0

/- Opposite corners of the two gap sides at a degree-two midpoint are
   the same physical angular corner, not only the same face. -/
theorem gap_opposite_sector_ne_source (hsimpleEdges : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) : P.gapOpposite s ≠ P.1 s.1 := by
  intro h
  have hX : R.other (P.gap s 0) = P.gap s 0 := by
    rcases hs : R.other (P.gap s 0) with ⟨f,k⟩
    unfold gapOpposite Ribbon.opposite at h
    rw [hs] at h
    change f = P.1 s.1 at h
    subst f
    have he := R.OtherSide_spec (P.gap s 0)
    rw [hs] at he
    exact congrArg (Sigma.mk (P.1 s.1)) (hsimpleEdges s.1 he)
  exact R.other_fixed_free _ hX

#print axioms both_gap_edges_same_opposite
end ChartSystem
end Ribbon
end OSP.Thrackle

namespace OSP.Thrackle
namespace Ribbon
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

theorem unique_second_sector_at_two (v : V) (s t u : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v) (hu : R.vertex u.1 u.2 = v)
    (h2 : G.degree v = 2) (hST : s ≠ t) (hSU : s ≠ u) : t = u := by
  obtain ⟨i,rfl⟩ := R.sectorIndex_exists s v hs
  obtain ⟨j,rfl⟩ := R.sectorIndex_exists t v ht
  obtain ⟨k,rfl⟩ := R.sectorIndex_exists u v hu
  let f : ZMod (G.degree v) ≃+* ZMod 2 := ZMod.ringEquivCongr h2
  have hi : f i ≠ f j := fun h => hST (congrArg (R.sectorAt v) (f.injective h))
  have hj : f i ≠ f k := fun h => hSU (congrArg (R.sectorAt v) (f.injective h))
  have hF : ∀ i j k : ZMod 2, i ≠ j → i ≠ k → j = k := by decide
  exact congrArg (R.sectorAt v) (f.injective (hF _ _ _ hi hj))

namespace ChartSystem
variable (P : R.ChartSystem T)

theorem receiver_exists (s : Dart T) :
    ∃ c : R.Side, c.1 = P.gapOpposite s ∧ R.vertex c.1 c.2 = P.gapMiddle s ∧
      R.edgeAt (P.gap s 0) ∈ R.SecEdges c := by
  exact R.corner_of_opposite_side (P.gap s 0) (P.gapMiddle s) (by
    apply (R.end_vertices_in_edge _ _).mpr
    exact Or.inr ((congrArg (fun d : R.Side => R.vertex d.1 d.2) (P.gap_next s))))

noncomputable def receiver (s : Dart T) : R.Side := Classical.choose (P.receiver_exists s)

theorem receiver_face (s : Dart T) : (P.receiver s).1 = P.gapOpposite s :=
  (Classical.choose_spec (P.receiver_exists s)).1

theorem receiver_vertex (s : Dart T) :
    R.vertex (P.receiver s).1 (P.receiver s).2 = P.gapMiddle s :=
  (Classical.choose_spec (P.receiver_exists s)).2.1

theorem receiver_edges (s : Dart T) (hd : G.degree (P.gapMiddle s) = 2) :
    R.SecEdges (P.receiver s) = P.gapKey s := by
  have hsec := R.degree_two_sectors_have_same_rays (P.receiver s) (P.gap s 1) _ hd
    (P.receiver_vertex s) rfl
  have hprev : R.prevSide (P.gap s 1) = P.gap s 0 := by rw [←P.gap_next,R.prev_nextSide]
  exact hsec.trans (by rw [R.sector_edges_side_pair,hprev]; rfl)

theorem receiver_injective_on_degree_two (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    {s t : Dart T} (hds : G.degree (P.gapMiddle s) = 2) (hdt : G.degree (P.gapMiddle t) = 2)
    (he : P.receiver s = P.receiver t) : s = t := by
  have hv : P.gapMiddle s = P.gapMiddle t :=
    (P.receiver_vertex s).symm.trans ((congrArg (fun d : R.Side => R.vertex d.1 d.2) he).trans
      (P.receiver_vertex t))
  have hns : P.receiver s ≠ P.gap s 1 := by
    intro h
    exact P.gap_opposite_sector_ne_source hE s ((P.receiver_face s).symm.trans (congrArg Sigma.fst h))
  have hnt : P.receiver s ≠ P.gap t 1 := by
    intro h
    exact P.gap_opposite_sector_ne_source hE t
      ((P.receiver_face t).symm.trans (congrArg Sigma.fst (he.symm.trans h)))
  have hs := R.unique_second_sector_at_two (P.gapMiddle s) (P.receiver s) (P.gap s 1) (P.gap t 1)
    (P.receiver_vertex s) rfl hv.symm hds hns hnt
  exact congrArg Prod.fst (P.gapSystem_injective (a₁ := (s,1)) (a₂ := (t,1)) hs)

theorem other_gap_labels (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (hd : G.degree (P.gapMiddle s) = 2) (i : Fin 2) :
    (R.other (P.gap s i)).1 = P.gapOpposite s := by
  fin_cases i
  · rfl
  · exact P.both_gap_edges_same_opposite hE s hd

theorem receiver_side_injective :
    Function.Injective (fun a : Dart T × Fin 2 => R.other (P.gap a.1 a.2)) :=
  R.other_involution.injective.comp P.gapSystem_injective

#print axioms receiver_edges
#print axioms receiver_injective_on_degree_two
#print axioms receiver_side_injective
end ChartSystem
end Ribbon
end OSP.Thrackle

namespace OSP.Thrackle
namespace Ribbon
namespace ChartSystem

variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F} (P : R.ChartSystem T)

theorem unmarked_sector_is_gapMiddle {t : T} (c : R.Side) (hT : c.1 = P.1 t)
    (hu : ¬R.IsOctagon (R.opposite c)) (hv : ¬R.IsOctagon (R.opposite (R.prevSide c))) :
    ∃ j, c = P.gap (t,j) 1 := by
  rcases c with ⟨f,k⟩
  change f = P.1 t at hT
  subst f
  obtain ⟨j,i,hi⟩ := P.chart_covers_sides t k
  rcases hi with hi | hi
  · exact False.elim (hu (by rw [hi]; exact P.opposite_run_len _ _))
  · fin_cases i
    · exact False.elim (hv (by
        have h : (⟨P.1 t,k⟩ : R.Side) = P.gap (t,j) 0 := hi
        rw [h,P.prev_gap_run]
        exact P.opposite_run_len _ _))
    · exact ⟨j,hi⟩

theorem receiver_unmarked (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (hd : G.degree (P.gapMiddle s) = 2) (c : R.Side)
    (hc : c = P.receiver s ∨ c = R.prevSide (P.receiver s)) :
    ¬R.IsOctagon (R.opposite c) := by
  have hM : R.edgeAt c ∈ R.SecEdges (P.receiver s) :=
    corner_of_occurrence_at hc
  rw [P.receiver_edges s hd] at hM
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, R.edgeAt c = R.edgeAt (P.gap s i) := by
    rcases Finset.mem_insert.mp hM with hh | hh
    · exact ⟨0,hh⟩
    · exact ⟨1,Finset.mem_singleton.mp hh⟩
  have hface : c.1 = P.gapOpposite s := by
    rcases hc with rfl | rfl <;> exact P.receiver_face s
  have hc' : c ≠ P.gap s i := fun e =>
    P.gap_opposite_sector_ne_source hE s (hface.symm.trans (congrArg Sigma.fst e))
  have he := ((R.other_edge_fiber c (P.gap s i)).mp hi).resolve_left hc'
  rw [he]
  unfold Ribbon.opposite
  rw [R.other_involution]
  change ¬R.IsOctagon (P.1 s.1)
  unfold Ribbon.IsOctagon
  rw [(P.2 s.1).length]
  decide

theorem ordinary_degree_three_boundary_receiver_nonregular
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (hd : G.degree (P.gapMiddle s) = 2)
    (hS : G.degree (P.gapStart s) = 3) (hT : G.degree (P.gapEnd s) = 3)
    (hb : P.mate s = s) :
    ∀ t : T, P.gapOpposite s ≠ P.1 t := by
  intro t he
  have hface : (P.receiver s).1 = P.1 t := (P.receiver_face s).trans he
  obtain ⟨j,hj⟩ := P.unmarked_sector_is_gapMiddle (P.receiver s) hface
    (P.receiver_unmarked hE s hd _ (Or.inl rfl)) (P.receiver_unmarked hE s hd _ (Or.inr rfl))
  let a : Dart T := (t,j)
  have ha : P.receiver s = P.gap a 1 := hj
  have hKey : P.gapKey s = P.gapKey a := by
    rw [←P.receiver_edges s hd,ha,R.sector_edges_side_pair]
    have hp : R.prevSide (P.gap a 1) = P.gap a 0 := by rw [←P.gap_next,R.prev_nextSide]
    rw [hp]
    rfl
  have hne : s ≠ a := by
    intro he'
    apply P.gap_opposite_sector_ne_source hE s
    rw [he,he']
  have hend : G.degree (P.gapStart a) = 3 ∧ G.degree (P.gapEnd a) = 3 := by
    rcases P.orientations_of_same_path hV hE s a hKey with ⟨_,h1,_,h2⟩ | ⟨_,h1,_,h2⟩
    · exact ⟨h1 ▸ hS,h2 ▸ hT⟩
    · exact ⟨h2 ▸ hT,h1 ▸ hS⟩
  exact hne (hb.symm.trans (P.mate_of_candidate ⟨hne,hKey,hS,hT,hend⟩))

#print axioms ordinary_degree_three_boundary_receiver_nonregular
end ChartSystem
end Ribbon
end OSP.Thrackle
