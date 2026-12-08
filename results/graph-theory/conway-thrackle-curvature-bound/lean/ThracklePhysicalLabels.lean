import ThracklePhysicalMate

namespace OSP.Thrackle
namespace Ribbon
namespace ChartSystem
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F} (P : R.ChartSystem T)

def endpointSet (G : PlaneGraph V E) (e : E) : Finset V := {G.left e,G.right e}

theorem endpoints_of_side (s : R.Side) :
    endpointSet G (R.edgeAt s) = {R.vertex s.1 s.2,R.vertex (R.nextSide s).1 (R.nextSide s).2} := by
  rcases R.joins s.1 s.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · unfold endpointSet Ribbon.edgeAt Ribbon.nextSide
    rw [h1,h2]
  · unfold endpointSet Ribbon.edgeAt Ribbon.nextSide
    rw [h1,h2]
    exact Finset.pair_comm _ _

theorem endpoints_gap_zero (s : Dart T) :
    endpointSet G (R.edgeAt (P.gap s 0)) = {P.gapStart s,P.gapMiddle s} := by
  rw [endpoints_of_side (R := R),P.gap_next]
  rfl

theorem endpoints_gap_one (s : Dart T) :
    endpointSet G (R.edgeAt (P.gap s 1)) = {P.gapMiddle s,P.gapEnd s} :=
  endpoints_of_side (R := R) _

theorem start_ne_middle (s : Dart T) : P.gapStart s ≠ P.gapMiddle s := by
  have h := R.nextSide_vertex_ne (P.gap s 0)
  rwa [P.gap_next] at h

theorem middle_ne_end (s : Dart T) : P.gapMiddle s ≠ P.gapEnd s :=
  R.nextSide_vertex_ne _

theorem start_ne_end
    (hsimple : ∀ t, Function.Injective (R.vertex (P.1 t))) (s : Dart T) :
    P.gapStart s ≠ P.gapEnd s := by
  intro he
  have h := hsimple s.1 he
  change ((P.2 s.1).start + ((4*s.2.val+2+0 : ℕ) : ZMod (R.len (P.1 s.1)))) =
    (P.2 s.1).start + ((4*s.2.val+2+1 : ℕ) : ZMod (R.len (P.1 s.1))) + 1 at h
  have hZ : (2 : ZMod (R.len (P.1 s.1))) = 0 := by
    push_cast at h
    linear_combination -h
  have hd := (ZMod.natCast_eq_zero_iff 2 (R.len (P.1 s.1))).mp hZ
  rw [(P.2 s.1).length] at hd
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
  omega

theorem shared_path_vertices
    (a b c x y z : V) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : ({a,b} : Finset V) = {x,y}) (h2 : ({b,c} : Finset V) = {y,z}) :
    a = x ∧ b = y ∧ c = z := by
  rcases ends_eq_iff_pair hab h1 with ⟨hax,hby⟩ | ⟨hbx,hay⟩
  · rcases ends_eq_iff_pair hbc h2 with ⟨_,hcz⟩ | ⟨_,hbz⟩
    · exact ⟨hax,hby,hcz⟩
    · exact False.elim (hyz (hby.symm.trans hbz))
  · rcases ends_eq_iff_pair hbc h2 with ⟨hby,_⟩ | ⟨_,hbz⟩
    · exact False.elim (hxy (hbx.symm.trans hby))
    · exact False.elim (hxz (hbx.symm.trans hbz))

theorem orientations_of_same_path
    (hsimple : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hsimpleEdges : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s t : Dart T) (he : P.gapKey s = P.gapKey t) :
    ((R.edgeAt (P.gap s 0) = R.edgeAt (P.gap t 0) ∧
      R.edgeAt (P.gap s 1) = R.edgeAt (P.gap t 1)) ∧
      P.gapStart s = P.gapStart t ∧ P.gapMiddle s = P.gapMiddle t ∧ P.gapEnd s = P.gapEnd t)
    ∨ ((R.edgeAt (P.gap s 0) = R.edgeAt (P.gap t 1) ∧
      R.edgeAt (P.gap s 1) = R.edgeAt (P.gap t 0)) ∧
      P.gapStart s = P.gapEnd t ∧ P.gapMiddle s = P.gapMiddle t ∧ P.gapEnd s = P.gapStart t) := by
  have hne : R.edgeAt (P.gap s 0) ≠ R.edgeAt (P.gap s 1) := by
    intro he
    have hpos := hsimpleEdges s.1 he
    have hx : P.gap s 0 = P.gap s 1 := congrArg (Sigma.mk (P.1 s.1)) hpos
    have hwrong : (0 : Fin 2) = 1 :=
      congrArg (fun q : Dart T × Fin 2 => q.2) (P.gapSystem_injective (a₁ := (s,0)) (a₂ := (s,1)) hx)
    exact (by decide : (0 : Fin 2) ≠ 1) hwrong
  rcases ends_eq_iff_pair hne he with ⟨h1,h2⟩ | ⟨h2,h1⟩
  · left
    refine ⟨⟨h1,h2⟩,shared_path_vertices (P.gapStart s) (P.gapMiddle s) (P.gapEnd s)
      (P.gapStart t) (P.gapMiddle t) (P.gapEnd t)
      (P.start_ne_middle s) (P.middle_ne_end s) (P.start_ne_end hsimple s)
      (P.start_ne_middle t) (P.middle_ne_end t) (P.start_ne_end hsimple t) ?_ ?_⟩
    · rw [←P.endpoints_gap_zero,←P.endpoints_gap_zero,h1]
    · rw [←P.endpoints_gap_one,←P.endpoints_gap_one,h2]
  · right
    refine ⟨⟨h1,h2⟩,shared_path_vertices (P.gapStart s) (P.gapMiddle s) (P.gapEnd s)
      (P.gapEnd t) (P.gapMiddle t) (P.gapStart t)
      (P.start_ne_middle s) (P.middle_ne_end s) (P.start_ne_end hsimple s)
      (P.middle_ne_end t).symm (P.start_ne_middle t).symm (P.start_ne_end hsimple t).symm ?_ ?_⟩
    · rw [←P.endpoints_gap_zero,Finset.pair_comm (P.gapEnd t),←P.endpoints_gap_one,h1]
    · rw [←P.endpoints_gap_one,Finset.pair_comm (P.gapMiddle t),←P.endpoints_gap_zero,h2]


def endSector (s : Dart T) (i : Fin 2) : R.Side :=
  if i = 0 then P.gap s 0 else R.nextSide (P.gap s 1)
def endRun (s : Dart T) (i : Fin 2) : R.Side :=
  if i = 0 then P.run s 1 else P.run (nextCorner s) 0
def endVertex (s : Dart T) (i : Fin 2) : V :=
  R.vertex (P.endSector s i).1 (P.endSector s i).2
def endLabel (s : Dart T) (i : Fin 2) : F :=
  if i = 0 then P.label s else P.label (nextCorner s)

theorem endSector_face (s : Dart T) (i : Fin 2) : (P.endSector s i).1 = P.1 s.1 := by
  fin_cases i <;> rfl

theorem endEdge_set (s : Dart T) (i : Fin 2) :
    R.SecEdges (P.endSector s i) = {R.edgeAt (P.gap s i), R.edgeAt (P.endRun s i)} := by
  fin_cases i
  · change R.SecEdges (P.gap s 0) = {R.edgeAt (P.gap s 0),R.edgeAt (P.run s 1)}
    rw [R.sector_edges_side_pair,P.prev_gap_run,Finset.pair_comm]
  · change R.SecEdges (R.nextSide (P.gap s 1)) =
      {R.edgeAt (P.gap s 1),R.edgeAt (P.run (nextCorner s) 0)}
    rw [R.sector_edges_side_pair,R.prev_nextSide,P.next_gap_run]

theorem endRun_opposite (s : Dart T) (i : Fin 2) :
    R.opposite (P.endRun s i) = P.endLabel s i := by
  fin_cases i
  · exact P.opposite_run s 1
  · exact P.opposite_run (nextCorner s) 0

theorem endLabel_ne_face (s : Dart T) (i : Fin 2) : P.endLabel s i ≠ P.1 s.1 := by
  intro he
  have hLen : R.len (P.endLabel s i) = 8 := by
    fin_cases i
    · exact P.label_length s
    · exact P.label_length (nextCorner s)
  rw [he,(P.2 s.1).length] at hLen
  omega

theorem distinct_end_edges (hmin : ∀ v, 2 ≤ G.degree v) (s : Dart T) (i : Fin 2) :
    R.edgeAt (P.gap s i) ≠ R.edgeAt (P.endRun s i) := by
  intro he
  have hcard : (R.SecEdges (P.endSector s i)).card = 1 := by rw [P.endEdge_set,he]; simp
  rw [R.sector_edges_side_pair] at hcard
  have h' := R.corner_sector_edges_ne (P.endSector s i) (hmin _)
  simp [h'] at hcard

theorem end_label_match (hmin : ∀ v, 2 ≤ G.degree v)
    (s t : Dart T) (i j : Fin 2) (hf : s.1 ≠ t.1)
    (hv : P.endVertex s i = P.endVertex t j)
    (he : R.edgeAt (P.gap s i) = R.edgeAt (P.gap t j))
    (hdeg : G.degree (P.endVertex s i) = 3) :
    P.endLabel s i = P.endLabel t j := by
  rw [←P.endRun_opposite,←P.endRun_opposite]
  exact R.degree_three_same_neighbor (P.endVertex s i) (P.endSector s i) (P.endSector t j)
    (P.endRun s i) (P.endRun t j) rfl hv.symm hdeg
    (by rw [P.endSector_face,P.endSector_face]; exact fun h => hf (P.1.injective h))
    (R.edgeAt (P.gap s i)) (R.edgeAt (P.endRun s i)) (R.edgeAt (P.endRun t j))
    (P.distinct_end_edges hmin s i) (by rw [he]; exact P.distinct_end_edges hmin t j) (P.endEdge_set s i) (by rw [he,P.endEdge_set])
    rfl rfl
    (by rw [P.endRun_opposite,P.endSector_face]; exact P.endLabel_ne_face s i)
    (by rw [P.endRun_opposite,P.endSector_face]; exact P.endLabel_ne_face t j)

theorem mate_labels (hmin : ∀ v, 2 ≤ G.degree v)
    (hsimple : ∀ t : T, Function.Injective (R.vertex (P.1 t)))
    (hsimpleEdges : ∀ t : T, Function.Injective (R.edge (P.1 t))) (s : Dart T) :
    (rawEnds s).image P.label = (rawEnds (P.mate s)).image P.label := by
  by_cases hq : P.mate s = s
  · rw [hq]
  · let t := P.mate s
    have h := P.mate_has_candidate s hq
    have hf := (P.candidate_distinct_faces hsimpleEdges h).symm
    rcases P.orientations_of_same_path hsimple hsimpleEdges s t h.2.1 with ⟨⟨h0,h1⟩,hS,hM,hE⟩ |
       ⟨⟨h0,h1⟩,hS,hM,hE⟩
    · have hA : P.label s = P.label t := P.end_label_match hmin s t 0 0 hf hS h0 h.2.2.1
      have hB : P.label (nextCorner s) = P.label (nextCorner t) :=
        P.end_label_match hmin s t 1 1 hf hE h1 h.2.2.2.1
      change (rawEnds s).image P.label = (rawEnds t).image P.label
      simp [rawEnds,hA,hB]
    · have hA : P.label s = P.label (nextCorner t) :=
        P.end_label_match hmin s t 0 1 hf hS h0 h.2.2.1
      have hB : P.label (nextCorner s) = P.label t :=
        P.end_label_match hmin s t 1 0 hf hE h1 h.2.2.2.1
      change (rawEnds s).image P.label = (rawEnds t).image P.label
      simp [rawEnds,hA,hB,Finset.pair_comm]

#print axioms mate_labels
#print axioms orientations_of_same_path
end ChartSystem
end Ribbon
end OSP.Thrackle
