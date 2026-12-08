import ThracklePhysicalSlots

namespace OSP.Thrackle
namespace Ribbon
namespace ChartSystem
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {G : PlaneGraph V E} {R : Ribbon G F} (P : R.ChartSystem T)

theorem gapSystem_injective :
    Function.Injective (fun a : Dart T × Fin 2 => P.gap a.1 a.2) := by
  rintro ⟨⟨t,k⟩,j⟩ ⟨⟨u,l⟩,h⟩ he
  have htu : t = u := P.1.injective (congrArg Sigma.fst he)
  subst u
  have hh := (P.2 t).gap_injective (a₁ := (k,j)) (a₂ := (l,h)) he
  exact Prod.ext (Prod.ext rfl (congrArg (fun q : Fin 3 × Fin 2 => q.1) hh))
    (congrArg (fun q : Fin 3 × Fin 2 => q.2) hh)

def gapKey (s : Dart T) : Finset E := {R.edgeAt (P.gap s 0),R.edgeAt (P.gap s 1)}

def gapStart (s : Dart T) : V := R.vertex (P.gap s 0).1 (P.gap s 0).2
def gapMiddle (s : Dart T) : V := R.vertex (P.gap s 1).1 (P.gap s 1).2
def gapEnd (s : Dart T) : V :=
  R.vertex (R.nextSide (P.gap s 1)).1 (R.nextSide (P.gap s 1)).2

theorem gap_next (s : Dart T) : R.nextSide (P.gap s 0) = P.gap s 1 :=
  (P.2 s.1).gap_next s.2

theorem prev_gap_run (s : Dart T) : R.prevSide (P.gap s 0) = P.run s 1 :=
  (P.2 s.1).prev_gap_run s.2

theorem next_gap_run (s : Dart T) : R.nextSide (P.gap s 1) = P.run (nextCorner s) 0 :=
  (P.2 s.1).next_gap_run s.2

def GapCandidate (s t : Dart T) : Prop :=
  s ≠ t ∧ P.gapKey s = P.gapKey t ∧
  G.degree (P.gapStart s) = 3 ∧ G.degree (P.gapEnd s) = 3 ∧
  G.degree (P.gapStart t) = 3 ∧ G.degree (P.gapEnd t) = 3

theorem candidate_symm {s t : Dart T} (h : P.GapCandidate s t) : P.GapCandidate t s :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.1,h.2.2.2.1⟩

theorem key_equal_match {s t : Dart T} (h : P.gapKey s = P.gapKey t) :
    ∃ i : Fin 2, R.edgeAt (P.gap t i) = R.edgeAt (P.gap s 0) := by
  have hm : R.edgeAt (P.gap s 0) ∈ P.gapKey t := by rw [←h]; simp [gapKey]
  change R.edgeAt (P.gap s 0) ∈ ({R.edgeAt (P.gap t 0),R.edgeAt (P.gap t 1)} : Finset E) at hm
  rcases Finset.mem_insert.mp hm with h | h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,(Finset.mem_singleton.mp h).symm⟩

theorem candidate_unique {s t u : Dart T} (ht : P.GapCandidate s t)
    (hu : P.GapCandidate s u) : t = u := by
  obtain ⟨i,hi⟩ := P.key_equal_match ht.2.1
  obtain ⟨j,hj⟩ := P.key_equal_match hu.2.1
  have hh (v : Dart T) (i : Fin 2) (hn : s ≠ v)
      (hi : R.edgeAt (P.gap v i) = R.edgeAt (P.gap s 0)) :
      P.gap v i = R.other (P.gap s 0) := by
    rcases (R.other_edge_fiber _ _).mp hi with he | he
    · exfalso
      exact hn (congrArg Prod.fst (P.gapSystem_injective (a₁ := (v,i)) (a₂ := (s,0)) he)).symm
    · exact he
  exact congrArg Prod.fst (P.gapSystem_injective (a₁ := (t,i)) (a₂ := (u,j))
    ((hh t i ht.1 hi).trans (hh u j hu.1 hj).symm))

noncomputable def mate (s : Dart T) : Dart T := by
  classical
  exact if h : ∃ t, P.GapCandidate s t then Classical.choose h else s

theorem mate_of_candidate {s t : Dart T} (h : P.GapCandidate s t) : P.mate s = t := by
  have he : ∃ q, P.GapCandidate s q := ⟨t,h⟩
  simpa only [mate,dif_pos he] using P.candidate_unique (Classical.choose_spec he) h

theorem mate_has_candidate (s : Dart T) (h : P.mate s ≠ s) : P.GapCandidate s (P.mate s) := by
  classical
  by_cases he : ∃ t, P.GapCandidate s t
  · simpa only [mate,dif_pos he] using Classical.choose_spec he
  · exact False.elim (h (by simp [mate,he]))

theorem mate_involutive : Function.Involutive P.mate := by
  intro s
  by_cases h : P.mate s = s
  · rw [h,h]
  · exact P.mate_of_candidate (P.candidate_symm (P.mate_has_candidate s h))

theorem candidate_distinct_faces (hsimple : ∀ t, Function.Injective (R.edge (P.1 t)))
    {s t : Dart T} (h : P.GapCandidate s t) : t.1 ≠ s.1 := by
  intro he
  rcases s with ⟨s,k⟩
  rcases t with ⟨t,l⟩
  change t = s at he
  subst t
  obtain ⟨j,hj⟩ := P.key_equal_match h.2.1
  change R.edge (P.1 s) (P.gap (s,l) j).2 = R.edge (P.1 s) (P.gap (s,k) 0).2 at hj
  have hd : P.gap (s,l) j = P.gap (s,k) 0 := congrArg (Sigma.mk (P.1 s)) (hsimple s hj)
  exact h.1 (congrArg Prod.fst (P.gapSystem_injective
    (a₁ := ((s,l),j)) (a₂ := ((s,k),0)) hd)).symm

#print axioms mate_involutive
#print axioms candidate_distinct_faces
end ChartSystem
end Ribbon
end OSP.Thrackle
