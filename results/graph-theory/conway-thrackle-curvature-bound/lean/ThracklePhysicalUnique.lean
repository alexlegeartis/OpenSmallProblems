import ThracklePhysicalLabels

namespace OSP.Thrackle
namespace Ribbon

variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

theorem secEdge_incident {s : R.Side} {e : E} (he : e ∈ R.SecEdges s) :
    G.Incident (R.vertex s.1 s.2) e := by
  rw [R.sector_edges_side_pair] at he
  rcases Finset.mem_insert.mp he with rfl | he
  · apply (R.end_vertices_in_edge _ _).mpr
    exact Or.inr (by rw [R.next_prevSide])
  · rcases Finset.mem_singleton.mp he with rfl
    exact (R.end_vertices_in_edge _ _).mpr (Or.inl rfl)

namespace ChartSystem
variable (P : R.ChartSystem T)

theorem end_incident (s : Dart T) (i : Fin 2) :
    G.Incident (P.endVertex s i) (R.edgeAt (P.endRun s i)) :=
  secEdge_incident (by rw [P.endEdge_set]; simp)

theorem end_contains_label_vertex (s : Dart T) (i : Fin 2) :
    ∃ k : ZMod (R.len (P.endLabel s i)), R.vertex (P.endLabel s i) k = P.endVertex s i := by
  obtain ⟨⟨f,k⟩,hf,hv,_⟩ := R.corner_of_opposite_side (P.endRun s i) (P.endVertex s i)
    (P.end_incident s i)
  rw [P.endRun_opposite] at hf
  change f = P.endLabel s i at hf
  subst f
  exact ⟨k,hv⟩

theorem gap_adjacency (s : Dart T) :
    G.Adjacent (P.gapStart s) (P.gapMiddle s) ∧
      G.Adjacent (P.gapMiddle s) (P.gapEnd s) := by
  constructor
  · refine ⟨R.edgeAt (P.gap s 0),?_⟩
    have h := R.joins (P.gap s 0).1 (P.gap s 0).2
    change ((G.left (R.edgeAt (P.gap s 0)) = P.gapStart s ∧
      G.right (R.edgeAt (P.gap s 0)) = R.vertex (R.nextSide (P.gap s 0)).1 (R.nextSide (P.gap s 0)).2) ∨
      (G.right (R.edgeAt (P.gap s 0)) = P.gapStart s ∧
      G.left (R.edgeAt (P.gap s 0)) = R.vertex (R.nextSide (P.gap s 0)).1 (R.nextSide (P.gap s 0)).2)) at h
    rwa [P.gap_next] at h
  · exact ⟨R.edgeAt (P.gap s 1),R.joins _ _⟩

theorem same_endpoint_labels_degree (hmin : ∀ v, 2 ≤ G.degree v)
    (hsimple : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (s t : Dart T) (i j : Fin 2) (hf : s.1 ≠ t.1)
    (hv : P.endVertex s i = P.endVertex t j)
    (he : R.edgeAt (P.gap s i) = R.edgeAt (P.gap t j))
    (hl : P.endLabel s i = P.endLabel t j) :
    G.degree (P.endVertex s i) = 3 := by
  have h₀ : (P.endSector s i).1 ≠ (P.endSector t j).1 := by
    rw [P.endSector_face,P.endSector_face]
    exact fun h => hf (P.1.injective h)
  exact R.same_simple_neighbor_degree_three (P.endVertex s i) (P.endSector s i) (P.endSector t j)
    (P.endRun s i) (P.endRun t j) rfl hv.symm (hmin _)
    (fun h => h₀ (congrArg Sigma.fst h))
    (R.edgeAt (P.gap s i)) (R.edgeAt (P.endRun s i)) (R.edgeAt (P.endRun t j))
    (P.distinct_end_edges hmin s i) (by rw [he]; exact P.distinct_end_edges hmin t j)
    (P.endEdge_set s i) (by rw [he,P.endEdge_set]) rfl rfl
    (P.end_incident s i) (by rw [hv]; exact P.end_incident t j)
    (by rw [P.endRun_opposite,P.endSector_face]; exact P.endLabel_ne_face s i)
    (by rw [P.endRun_opposite,P.endSector_face]; exact P.endLabel_ne_face t j)
    (by rwa [P.endRun_opposite,P.endRun_opposite])
    (hsimple _ (by rw [P.endRun_opposite]; fin_cases i <;> exact P.label_length _))
    h₀

theorem distinct_faces_same_key (hsimpleEdges : ∀ t, Function.Injective (R.edge (P.1 t)))
    {s t : Dart T} (hn : s ≠ t) (he : P.gapKey s = P.gapKey t) : s.1 ≠ t.1 := by
  intro h
  rcases s with ⟨s,k⟩
  rcases t with ⟨t,l⟩
  change s = t at h
  subst t
  obtain ⟨j,hj⟩ := P.key_equal_match he
  change R.edge (P.1 s) (P.gap (s,l) j).2 = R.edge (P.1 s) (P.gap (s,k) 0).2 at hj
  have hd : P.gap (s,l) j = P.gap (s,k) 0 := congrArg (Sigma.mk (P.1 s)) (hsimpleEdges s hj)
  exact hn (congrArg Prod.fst (P.gapSystem_injective
    (a₁ := ((s,l),j)) (a₂ := ((s,k),0)) hd)).symm

theorem duplicated_same_path_labels_force_mate
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hsimpleOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hsimple : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hsimpleEdges : ∀ t, Function.Injective (R.edge (P.1 t)))
    {s t : Dart T} (hne : s ≠ t) (hkey : P.gapKey s = P.gapKey t)
    (hl : (rawEnds s).image P.label = (rawEnds t).image P.label)
    (hcompat : P.label s = P.label t → P.gapStart s ≠ P.gapEnd t)
    (hcompat' : P.label s = P.label (nextCorner t) → P.gapStart s ≠ P.gapStart t) :
    P.mate s = t := by
  have hf := P.distinct_faces_same_key hsimpleEdges hne hkey
  have hlabels := ends_eq_iff_pair (P.label_distinct s)
    (by simpa [rawEnds] using hl)
  apply P.mate_of_candidate
  refine ⟨hne,hkey,?_⟩
  rcases P.orientations_of_same_path hsimple hsimpleEdges s t hkey with
    ⟨⟨h0,h1⟩,hS,hM,hE⟩ | ⟨⟨h0,h1⟩,hS,hM,hE⟩
  · rcases hlabels with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have hA : G.degree (P.gapStart s) = 3 :=
        P.same_endpoint_labels_degree hmin hsimpleOct s t 0 0 hf hS h0 ha
      have hB : G.degree (P.gapEnd s) = 3 :=
        P.same_endpoint_labels_degree hmin hsimpleOct s t 1 1 hf hE h1 hb
      exact ⟨hA,hB,hS ▸ hA,hE ▸ hB⟩
    · exact False.elim (hcompat' ha hS)
  · rcases hlabels with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact False.elim (hcompat ha hS)
    · have hA : G.degree (P.gapStart s) = 3 :=
        P.same_endpoint_labels_degree hmin hsimpleOct s t 0 1 hf hS h0 ha
      have hB : G.degree (P.gapEnd s) = 3 :=
        P.same_endpoint_labels_degree hmin hsimpleOct s t 1 0 hf hE h1 hb
      exact ⟨hA,hB,hE ▸ hB,hS ▸ hA⟩

#print axioms duplicated_same_path_labels_force_mate
end ChartSystem
end Ribbon
end OSP.Thrackle

namespace OSP.Thrackle
namespace Ribbon

variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

def OnFace (f : F) (v : V) : Prop := ∃ k, R.vertex f k = v

structure OctagonData (R : Ribbon G F) where
  octagon : (f : F) → R.IsOctagon f → Octagon V
  vertices : ∀ f hf v, v ∈ (octagon f hf).vertices ↔ OnFace (R := R) f v
  cycle : ∀ f hf, ∃ C : CycleWitness G.Adjacent, C.support = (octagon f hf).vertices
  arc : ∀ f (hf : R.IsOctagon f) x y hx hy,
    ((octagon f hf).arc x y hx hy).IsChain G.Adjacent

def OctagonsSeparated (R : Ribbon G F) : Prop :=
  ∀ f g, R.IsOctagon f → R.IsOctagon g → f ≠ g →
    ∀ a b, OnFace (R := R) f a → OnFace (R := R) g b →
      a ≠ b ∧ ¬G.Adjacent a b

namespace ChartSystem
variable (P : R.ChartSystem T)

theorem end_on_label (s : Dart T) (i : Fin 2) :
    OnFace (R := R) (P.endLabel s i) (P.endVertex s i) :=
  P.end_contains_label_vertex s i

theorem end_on_label_oct (s : Dart T) (i : Fin 2) : R.IsOctagon (P.endLabel s i) := by
  fin_cases i
  · exact P.label_length s
  · exact P.label_length (nextCorner s)

theorem middle_off_both_octagons (hsep : R.OctagonsSeparated) (s : Dart T) :
    ¬OnFace (R := R) (P.label s) (P.gapMiddle s) ∧
    ¬OnFace (R := R) (P.label (nextCorner s)) (P.gapMiddle s) := by
  have h0 := P.end_on_label s 0
  have h1 := P.end_on_label s 1
  have h := P.gap_adjacency s
  refine ⟨?_,?_⟩
  · intro hm
    exact (hsep _ _ (P.label_length s) (P.label_length (nextCorner s))
      (P.label_distinct s) _ _ hm h1).2 h.2
  · intro hm
    exact (hsep _ _ (P.label_length s) (P.label_length (nextCorner s))
      (P.label_distinct s) _ _ h0 hm).2 h.1

theorem same_label_paths_same_key (O : R.OctagonData) (hsep : R.OctagonsSeparated)
    (H : ShortCycleSparsity G.Adjacent)
    (s t : Dart T) (hl : (rawEnds s).image P.label = (rawEnds t).image P.label) :
    P.gapKey s = P.gapKey t := by
  let f := P.label s
  let g := P.label (nextCorner s)
  let hf := P.label_length s
  let hg := P.label_length (nextCorner s)
  let A := O.octagon f hf
  let B := O.octagon g hg
  have hAB : Disjoint A.vertices B.vertices := by
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    exact (hsep f g hf hg (P.label_distinct s) v v ((O.vertices f hf v).mp h1)
      ((O.vertices g hg v).mp h2)).1 rfl
  obtain ⟨C,hC⟩ := O.cycle f hf
  obtain ⟨D,hD⟩ := O.cycle g hg
  have hsA : P.gapStart s ∈ A.vertices := (O.vertices f hf _).mpr (P.end_on_label s 0)
  have hsB : P.gapEnd s ∈ B.vertices := (O.vertices g hg _).mpr (P.end_on_label s 1)
  have hsoA : P.gapMiddle s ∉ A.vertices := fun h =>
    (P.middle_off_both_octagons hsep s).1 ((O.vertices f hf _).mp h)
  have hsoB : P.gapMiddle s ∉ B.vertices := fun h =>
    (P.middle_off_both_octagons hsep s).2 ((O.vertices g hg _).mp h)
  let p : GapPath V A B := ⟨P.gapStart s,P.gapMiddle s,P.gapEnd s,hsA,hsB,hsoA,hsoB⟩
  have hz := P.gap_adjacency s
  have ht := P.gap_adjacency t
  have hw : (f = P.label t ∧ g = P.label (nextCorner t)) ∨
      (g = P.label t ∧ f = P.label (nextCorner t)) :=
    ends_eq_iff_pair (P.label_distinct s) (by simpa [rawEnds] using hl)
  have edgeUnique : ∀ {e₁ e₂ : E}, endpointSet G e₁ = endpointSet G e₂ → e₁ = e₂ := by
    intro e₁ e₂ he
    have hh := ends_eq_iff_pair (G.noLoops e₁) he
    exact G.noParallel _ _ (hh.imp id (fun h => ⟨h.2,h.1⟩))
  rcases hw with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · let q : GapPath V A B := ⟨P.gapStart t,P.gapMiddle t,P.gapEnd t,
        (O.vertices f hf _).mpr (ha.symm ▸ P.end_on_label t 0),
        (O.vertices g hg _).mpr (hb.symm ▸ P.end_on_label t 1),
        fun h => (P.middle_off_both_octagons hsep t).1 (ha ▸ (O.vertices f hf _).mp h),
        fun h => (P.middle_off_both_octagons hsep t).2 (hb ▸ (O.vertices g hg _).mp h)⟩
    have hpq := no_distinct_physical_gap_paths G.Adjacent G.adjacent_symm H A B hAB
      (O.arc f hf) (O.arc g hg) C D hC hD p q hz.1 hz.2 ht.1 ht.2
    have h1 : P.gapStart s = P.gapStart t := congrArg GapPath.src hpq
    have h2 : P.gapMiddle s = P.gapMiddle t := congrArg GapPath.mid hpq
    have h3 : P.gapEnd s = P.gapEnd t := congrArg GapPath.dst hpq
    unfold gapKey
    rw [edgeUnique (e₁ := R.edgeAt (P.gap s 0)) (e₂ := R.edgeAt (P.gap t 0)) (by rw [P.endpoints_gap_zero,P.endpoints_gap_zero,h1,h2]),
        edgeUnique (e₁ := R.edgeAt (P.gap s 1)) (e₂ := R.edgeAt (P.gap t 1)) (by rw [P.endpoints_gap_one,P.endpoints_gap_one,h2,h3])]
  · let q : GapPath V A B := ⟨P.gapEnd t,P.gapMiddle t,P.gapStart t,
        (O.vertices f hf _).mpr (ha.symm ▸ P.end_on_label t 1),
        (O.vertices g hg _).mpr (hb.symm ▸ P.end_on_label t 0),
        fun h => (P.middle_off_both_octagons hsep t).2 (ha ▸ (O.vertices f hf _).mp h),
        fun h => (P.middle_off_both_octagons hsep t).1 (hb ▸ (O.vertices g hg _).mp h)⟩
    have hpq := no_distinct_physical_gap_paths G.Adjacent G.adjacent_symm H A B hAB
      (O.arc f hf) (O.arc g hg) C D hC hD p q hz.1 hz.2
      (G.adjacent_symm ht.2) (G.adjacent_symm ht.1)
    have h1 : P.gapStart s = P.gapEnd t := congrArg GapPath.src hpq
    have h2 : P.gapMiddle s = P.gapMiddle t := congrArg GapPath.mid hpq
    have h3 : P.gapEnd s = P.gapStart t := congrArg GapPath.dst hpq
    unfold gapKey
    rw [edgeUnique (e₁ := R.edgeAt (P.gap s 0)) (e₂ := R.edgeAt (P.gap t 1)) (by rw [P.endpoints_gap_zero,P.endpoints_gap_one,h1,h2,Finset.pair_comm]),
        edgeUnique (e₁ := R.edgeAt (P.gap s 1)) (e₂ := R.edgeAt (P.gap t 0)) (by rw [P.endpoints_gap_one,P.endpoints_gap_zero,h2,h3,Finset.pair_comm])]
    exact Finset.pair_comm _ _

theorem boundary_labels_unique (O : R.OctagonData) (hsep : R.OctagonsSeparated)
    (H : ShortCycleSparsity G.Adjacent) (hmin : ∀ v, 2 ≤ G.degree v)
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s t : Dart T) (hs : P.mate s = s) (_ : P.mate t = t)
    (hl : (rawEnds s).image P.label = (rawEnds t).image P.label) : s = t := by
  by_contra he
  have hp := P.duplicated_same_path_labels_force_mate hmin hOct hV hE he
    (P.same_label_paths_same_key O hsep H s t hl) hl
    (fun h => (hsep _ _ (P.label_length t) (P.label_length (nextCorner t))
        (P.label_distinct t) _ _ (h ▸ P.end_on_label s 0) (P.end_on_label t 1)).1)
    (fun h => (hsep _ _ (P.label_length (nextCorner t)) (P.label_length t)
        (P.label_distinct t).symm _ _ (h ▸ P.end_on_label s 0) (P.end_on_label t 0)).1)
  exact he (hs.symm.trans hp)

theorem physical_patch_boundary_count [Fintype T]
    (O : R.OctagonData) (hsep : R.OctagonsSeparated) (H : ShortCycleSparsity G.Adjacent)
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hboundary : ∀ t, ∃ s : Dart T, P.mate s = s ∧
      Relation.ReflTransGen (PatchAdj P.mate) s.1 t) :
    Fintype.card T ≤ 3 * ((Finset.univ : Finset (Dart T)).filter (fun s => P.mate s = s)).card := by
  exact all_patch_triangles_le_three_boundary P.label P.mate P.mate_involutive P.runSlot
    P.labelled_runSlot_injective P.label_distinct (P.mate_labels hmin hV hE)
    (fun s hs => P.candidate_distinct_faces hE (P.mate_has_candidate s hs))
    (P.boundary_labels_unique O hsep H hmin hOct hV hE) hboundary

#print axioms physical_patch_boundary_count
end ChartSystem
end Ribbon
end OSP.Thrackle
