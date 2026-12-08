import ThracklePatchConstruct
import ThrackleRotation

namespace OSP.Thrackle

/-- A cyclic octagon with a short arc from every vertex to any other.  The
    arc is represented by its actual list of vertices, incl. both ends. -/
structure Octagon (V : Type*) [DecidableEq V] where
  vertices : Finset V
  card_vertices : vertices.card = 8
  arc (x y : V) (hx : x ∈ vertices) (hy : y ∈ vertices) : List V
  arc_head : ∀ x y hx hy, (arc x y hx hy).head? = some x
  arc_last : ∀ x y hx hy, (arc x y hx hy).getLast? = some y
  arc_mem : ∀ x y hx hy z, z ∈ arc x y hx hy → z ∈ vertices
  arc_nodup : ∀ x y hx hy, (arc x y hx hy).Nodup
  arc_short : ∀ x y hx hy, (arc x y hx hy).length ≤ 5

/-- A physical path of length two from a vertex on O to a vertex on P. -/
structure GapPath (V : Type*) [DecidableEq V] (O P : Octagon V) where
  src : V
  mid : V
  dst : V
  hsrc : src ∈ O.vertices
  hdst : dst ∈ P.vertices
  offSrc : mid ∉ O.vertices
  offDst : mid ∉ P.vertices

def Ear {V : Type*} [DecidableEq V] (adj : V → V → Prop) (O : Octagon V)
    (x y : V) (interior : List V) : Prop :=
  x ∈ O.vertices ∧ y ∈ O.vertices ∧ (x = y → 2 ≤ interior.length) ∧ interior.Nodup ∧
    (∀ v ∈ interior, v ∉ O.vertices) ∧
    (x :: (interior ++ [y])).IsChain adj

theorem different_gaps_give_short_ear {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    (hsym : Symmetric adj) (O P : Octagon V) (hOP : Disjoint O.vertices P.vertices)
    (pair : ∀ x y hx hy, (P.arc x y hx hy).IsChain adj)
    (g h : GapPath V O P) (hg1 : adj g.src g.mid) (hg2 : adj g.mid g.dst)
    (hh1 : adj h.src h.mid) (hh2 : adj h.mid h.dst)
    (hneq : g ≠ h) (hfirst : g.src ≠ h.src ∨ g.dst = h.dst) :
    ∃ xs, 0 < xs.length ∧ xs.length ≤ 7 ∧ Ear adj O g.src h.src xs := by
  classical
  by_cases he : g.mid = h.mid
  · by_cases hsrc : g.src = h.src
    · have hdst : g.dst = h.dst := hfirst.resolve_left (by simpa using hsrc)
      cases g; cases h; simp_all
    · refine ⟨[g.mid],by simp,by simp,g.hsrc,h.hsrc,by simp [hsrc],by simp,?_,?_⟩
      · simpa using g.offSrc
      · exact List.isChain_cons_cons.mpr ⟨hg1,List.isChain_cons_cons.mpr ⟨he ▸ hsym hh1,by simp⟩⟩
  · let A := P.arc g.dst h.dst g.hdst h.hdst
    have hhead : A.head? = some g.dst := P.arc_head _ _ _ _
    have hlast : A.getLast? = some h.dst := P.arc_last _ _ _ _
    have hA : A.Nodup := P.arc_nodup _ _ _ _
    have hshort : A.length ≤ 5 := P.arc_short _ _ _ _
    have haChain : A.IsChain adj := pair _ _ _ _
    have hmem (z) (hz : z ∈ A) : z ∈ P.vertices := P.arc_mem _ _ _ _ _ hz
    have hgA : g.mid ∉ A := fun hh => g.offDst (hmem _ hh)
    have hhA : h.mid ∉ A := fun hh => h.offDst (hmem _ hh)
    refine ⟨g.mid :: (A ++ [h.mid]),by simp,by simp; omega,g.hsrc,h.hsrc,by simp,?_,?_,?_⟩
    · simp [hgA,he,hA,hhA,List.nodup_append]
      exact fun a ha h => hhA (h ▸ ha)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact g.offSrc
      · rcases List.mem_append.mp hv with hv | hv
        · exact fun hv' => Finset.disjoint_left.mp hOP hv' (hmem _ hv)
        · have he' : v = h.mid := by simpa using hv
          simpa [he'] using h.offSrc
    · rw [List.isChain_cons]
      refine ⟨by simpa using hg1,?_⟩
      change (g.mid :: ((A ++ [h.mid]) ++ [h.src])).IsChain adj
      rw [List.append_assoc]
      rw [List.isChain_cons]
      constructor
      · have hs : (A ++ [h.mid,h.src]).head? = some g.dst := by
          cases hh : A <;> simp_all
        simpa [hs] using hg2
      · rw [List.isChain_append]
        refine ⟨haChain,?_,?_⟩
        · simp [List.isChain_cons,hsym hh1]
        · simp [hlast,hsym hh2]


structure CycleWitness {V : Type*} (adj : V → V → Prop) where
  start : V
  tail : List V
  len : 2 ≤ tail.length
  nodup : (start :: tail).Nodup
  walk : ((start :: tail) ++ [start]).IsChain adj

def CycleWitness.support {V : Type*} [DecidableEq V] {adj : V → V → Prop}
    (C : CycleWitness adj) : Finset V := (C.start :: C.tail).toFinset

/-- Song, Lemma 2(b), in the equivalent union-cardinality form for
    two simple cycles that have different vertex sets and intersect. -/
def ShortCycleSparsity {V : Type*} [DecidableEq V] (adj : V → V → Prop) : Prop :=
  ∀ C D : CycleWitness adj, C.support ≠ D.support →
    (C.support ∩ D.support).Nonempty → 17 ≤ (C.support ∪ D.support).card

theorem no_short_octagon_ear {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    (H : ShortCycleSparsity adj) (O : Octagon V)
    (arcwalk : ∀ x y hx hy, (O.arc x y hx hy).IsChain adj)
    (C : CycleWitness adj) (hC : C.support = O.vertices)
    {x y : V} {xs : List V} (he : Ear adj O x y xs) (hn : 0 < xs.length)
    (hl : xs.length ≤ 7) : False := by
  obtain ⟨hx,hy,hxx,hd,hoff,hw⟩ := he
  have hTail (L : List V) (hlO : ∀ z ∈ L, z ∈ O.vertices)
      (hnL : (x :: L).Nodup) :
      (x :: (xs ++ L)).Nodup := by
    rw [List.nodup_cons,List.nodup_append]
    refine ⟨?_,hd,(List.nodup_cons.mp hnL).2,?_⟩
    · intro hh
      rcases List.mem_append.mp hh with hh | hh
      · exact hoff x hh hx
      · exact (List.nodup_cons.mp hnL).1 hh
    · intro u hu v hv hEq
      subst v
      exact hoff u hu (hlO u hv)
  have hHit : ∀ D : CycleWitness adj, D.start = x →
      (∀ z ∈ D.support, z ∈ O.vertices ∪ xs.toFinset) →
      (∀ z ∈ xs, z ∈ D.support) → False := by
    intro D hstart hsub hincl
    have hnon : xs ≠ [] := List.ne_nil_of_length_pos hn
    let z := xs.head hnon
    have hz : z ∈ xs := List.head_mem hnon
    have hD : C.support ≠ D.support := by
      intro hh
      have hz' := hincl z hz
      rw [← hh,hC] at hz'
      exact hoff z hz hz'
    have hInter : (C.support ∩ D.support).Nonempty := ⟨x,by
      rw [Finset.mem_inter,hC]
      exact ⟨hx,by simp [CycleWitness.support,hstart]⟩⟩
    have hLarge := H C D hD hInter
    have hsubset : C.support ∪ D.support ⊆ O.vertices ∪ xs.toFinset := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (by simpa [hC] using hv)
      · exact hsub v hv
    have hLen := List.toFinset_card_le xs
    have hcap := Finset.card_union_le O.vertices xs.toFinset
    have hmon := Finset.card_le_card hsubset
    have hO := O.card_vertices
    omega
  by_cases hxy : x = y
  · subst y
    let D : CycleWitness adj := ⟨x,xs,hxx rfl,by
      simpa using hTail [] (by simp) (by simp),hw⟩
    apply hHit D rfl
    · intro z hz
      simp only [D,CycleWitness.support,List.mem_toFinset,List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
    · intro z hz
      simpa [D,CycleWitness.support] using (List.mem_cons_of_mem x hz)
  · let A := O.arc y x hy hx
    have hhead : A.head? = some y := O.arc_head _ _ _ _
    have hlast : A.getLast? = some x := O.arc_last _ _ _ _
    obtain ⟨q,hq⟩ := List.getLast?_eq_some_iff.mp hlast
    have hnq : q ≠ [] := by
      intro hz
      rw [hq,hz] at hhead
      simpa [hxy] using hhead
    have hs : A = y :: q.tail ++ [x] := by
      cases hh : q with
      | nil => exact False.elim (hnq hh)
      | cons w q' =>
        rw [hq,hh] at hhead ⊢
        simp_all
    let L := y :: q.tail
    have hLA : A = L ++ [x] := hs
    have hLn : (L ++ [x]).Nodup := hLA ▸ O.arc_nodup _ _ _ _
    have hxL : x ∉ L := by
      intro hh
      exact (List.nodup_append.mp hLn).2.2 x hh x (by simp) rfl
    have hLL : L.Nodup := (List.nodup_append.mp hLn).1
    have hLmem (z) (hz : z ∈ L) : z ∈ O.vertices :=
      O.arc_mem y x hy hx z (by change z ∈ A; rw [hLA]; exact List.mem_append_left _ hz)
    have hwalk : ((x :: (xs ++ L)) ++ [x]).IsChain adj := by
      change ((x :: xs) ++ [y]).IsChain adj at hw
      have harc : A.IsChain adj := arcwalk _ _ _ _
      rw [hLA] at harc
      change ((y :: q.tail) ++ [x]).IsChain adj at harc
      change (((x :: xs) ++ L) ++ [x]).IsChain adj
      rw [List.append_assoc]
      apply List.IsChain.append
      · exact hw.left_of_append
      · exact harc
      · have ha := (List.isChain_append.mp hw).2.2
        simpa [L] using ha
    have hLen : 2 ≤ (xs ++ L).length := by simp [L]; omega
    let D : CycleWitness adj := ⟨x,xs++L,hLen,hTail L hLmem (List.nodup_cons.mpr ⟨hxL,hLL⟩),hwalk⟩
    apply hHit D rfl
    · intro z hz
      simp only [D,CycleWitness.support,List.mem_toFinset,List.mem_cons,List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
      · exact Finset.mem_union_left _ (hLmem _ hz)
    · intro z hz
      simpa [D,CycleWitness.support] using (List.mem_cons_of_mem x (List.mem_append_left L hz))


def GapPath.reverse {V : Type*} [DecidableEq V] {O P : Octagon V}
    (g : GapPath V O P) : GapPath V P O :=
  ⟨g.dst,g.mid,g.src,g.hdst,g.hsrc,g.offDst,g.offSrc⟩

theorem no_distinct_physical_gap_paths {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    (hsym : Symmetric adj) (H : ShortCycleSparsity adj)
    (O P : Octagon V) (hOP : Disjoint O.vertices P.vertices)
    (oarcs : ∀ x y hx hy, (O.arc x y hx hy).IsChain adj)
    (parcs : ∀ x y hx hy, (P.arc x y hx hy).IsChain adj)
    (C D : CycleWitness adj) (hC : C.support = O.vertices) (hD : D.support = P.vertices)
    (g h : GapPath V O P) (hg1 : adj g.src g.mid) (hg2 : adj g.mid g.dst)
    (hh1 : adj h.src h.mid) (hh2 : adj h.mid h.dst) :
    g = h := by
  by_contra hneq
  by_cases hs : g.src ≠ h.src ∨ g.dst = h.dst
  · obtain ⟨xs,hn,hl,he⟩ := different_gaps_give_short_ear adj hsym O P hOP parcs
      g h hg1 hg2 hh1 hh2 hneq hs
    exact no_short_octagon_ear adj H O oarcs C hC he hn hl
  · have hrev : g.reverse ≠ h.reverse := by
      intro he
      exact hneq (congrArg GapPath.reverse he)
    obtain ⟨xs,hn,hl,he⟩ := different_gaps_give_short_ear adj hsym P O hOP.symm oarcs
      g.reverse h.reverse (hsym hg2) (hsym hg1) (hsym hh2) (hsym hh1) hrev
      (Or.inl (fun he => hs (Or.inr he)))
    exact no_short_octagon_ear adj H P parcs D hD he hn hl

#print axioms no_distinct_physical_gap_paths
#print axioms no_short_octagon_ear
#print axioms different_gaps_give_short_ear
end OSP.Thrackle
