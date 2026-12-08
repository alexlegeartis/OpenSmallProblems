import ThrackleRibbon
import Mathlib.Data.Fintype.Card

namespace OSP.Thrackle
namespace PlaneGraph
open scoped BigOperators

variable {V E : Type*} (G : PlaneGraph V E) (p : V)

abbrev WithoutVertex := {v : V // v ≠ p}
abbrev WithoutEdges := {e : E // ¬ G.Incident p e}

def deleteVertex : PlaneGraph (WithoutVertex p) (G.WithoutEdges p) where
  left := fun e => ⟨G.left e, fun h => e.property (Or.inl h)⟩
  right := fun e => ⟨G.right e, fun h => e.property (Or.inr h)⟩
  noLoops := by
    intro e h
    exact G.noLoops e (congrArg Subtype.val h)
  noParallel := by
    intro e f h
    apply Subtype.ext
    apply G.noParallel
    rcases h with h|h
    · exact Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
    · exact Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩

theorem delete_incident (v : WithoutVertex p) (e : G.WithoutEdges p) :
    (G.deleteVertex p).Incident v e ↔ G.Incident v.val e.val := by
  change (_ = v ∨ _ = v) ↔ _
  simp only [Subtype.ext_iff, PlaneGraph.Incident]
  rfl

def deleteDrawing (D : G.Drawing) : (G.deleteVertex p).Drawing where
  point := ⟨fun v => D.point v.val, D.point.injective.comp Subtype.val_injective⟩
  arc := fun e => D.arc e
  simple := fun e => D.simple e
  start := fun e => D.start e
  finish := fun e => D.finish e
  no_vertex_interior := by
    intro e v h
    exact (G.delete_incident p v e).mpr (D.no_vertex_interior e v h)

theorem deleteDrawing_thrackled (D : G.Drawing) (h : D.Thrackled) :
    (G.deleteDrawing p D).Thrackled := by
  intro e f hef
  have hn : e.val ≠ f.val := fun h => hef (Subtype.ext h)
  rcases h e f hn with he|he
  · rcases he with ⟨v,hv,hw,hs⟩
    have hvp : v ≠ p := fun h => e.property (h ▸ hv)
    exact Or.inl ⟨⟨v,hvp⟩,(G.delete_incident p _ _).mpr hv,
      (G.delete_incident p _ _).mpr hw,hs⟩
  · exact Or.inr ⟨fun v hh => he.1 v.val ⟨(G.delete_incident p _ _).mp hh.1,
      (G.delete_incident p _ _).mp hh.2⟩,he.2⟩

theorem delete_bipartite (h : G.Bipartite) : (G.deleteVertex p).Bipartite := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun v => c v, fun e => hc e⟩

theorem delete_adjacency_lift {v w : V} (hv : v ≠ p) (hw : w ≠ p)
    (h : G.Adjacent v w) :
    (G.deleteVertex p).Adjacent ⟨v,hv⟩ ⟨w,hw⟩ := by
  rcases h with ⟨e,h|h⟩
  · refine ⟨⟨e, ?_⟩, Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩
    intro he
    rcases he with he | he
    · exact hv (h.1.symm.trans he)
    · exact hw (h.2.symm.trans he)
  · refine ⟨⟨e, ?_⟩, Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩
    intro he
    rcases he with he | he
    · exact hw (h.2.symm.trans he)
    · exact hv (h.1.symm.trans he)

theorem unique_neighbor_of_degree_one [Fintype E] [DecidableEq V]
    (h : G.degree p = 1) : ∃ a : V, a ≠ p ∧ ∀ w, G.Adjacent p w ↔ w = a := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  have hm : ∀ f, G.Incident p f ↔ f = e := by
    intro f
    have h0 := congrArg (fun s : Finset E => f ∈ s) he
    simpa using (Iff.of_eq h0)
  have hep : G.Incident p e := (hm e).mpr rfl
  have hn := G.noLoops e
  rcases hep with hl|hr
  · refine ⟨G.right e, fun hr => hn (hl.trans hr.symm), ?_⟩
    intro w
    constructor
    · rintro ⟨f,hf|hf⟩
      · have hfe := (hm f).mp (Or.inl hf.1)
        exact (hfe ▸ hf.2).symm
      · have hfe := (hm f).mp (Or.inr hf.1)
        have hfp := hfe ▸ hf.1
        exact (hn (hl.trans hfp.symm)).elim
    · intro hwe
      exact ⟨e,Or.inl ⟨hl,hwe.symm⟩⟩
  · refine ⟨G.left e, fun hl => hn (hl.trans hr.symm), ?_⟩
    intro w
    constructor
    · rintro ⟨f,hf|hf⟩
      · have hfe := (hm f).mp (Or.inl hf.1)
        have hfp := hfe ▸ hf.1
        exact (hn (hfp.trans hr.symm)).elim
      · have hfe := (hm f).mp (Or.inr hf.1)
        exact (hfe ▸ hf.2).symm
    · intro hwe
      exact ⟨e,Or.inr ⟨hr,hwe.symm⟩⟩

theorem delete_connected_leaf [Fintype E] [DecidableEq V]
    (h : G.Connected) (hp : G.degree p = 1) : (G.deleteVertex p).Connected := by
  obtain ⟨a,ha,hu⟩ := G.unique_neighbor_of_degree_one p hp
  let π : V → WithoutVertex p := fun v => if hv : v = p then ⟨a,ha⟩ else ⟨v,hv⟩
  have hm (v w : V) (h : G.Adjacent v w) :
      Relation.ReflTransGen (G.deleteVertex p).Adjacent (π v) (π w) := by
    by_cases hv : v = p
    · subst v
      have hwa := (hu w).mp h
      subst w
      simp [π,ha,Relation.ReflTransGen.refl]
    · by_cases hw : w = p
      · subst w
        have hva := (hu v).mp (G.adjacent_symm h)
        subst v
        simp [π,ha,Relation.ReflTransGen.refl]
      · simpa [π,hv,hw] using
          Relation.ReflTransGen.single (G.delete_adjacency_lift p hv hw h)
  obtain ⟨r,hr⟩ := h
  refine ⟨π r, fun w => ?_⟩
  have aux (z : V) (path : Relation.ReflTransGen G.Adjacent r z) :
      Relation.ReflTransGen (G.deleteVertex p).Adjacent (π r) (π z) := by
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hlast ih => exact ih.trans (hm _ _ hlast)
  simpa [π,w.property] using aux w.val (hr w.val)

theorem card_delete_vertex [Fintype V] [DecidableEq V] :
    Fintype.card (WithoutVertex p) + 1 = Fintype.card V := by
  change Fintype.card {v : V // ¬ v = p} + 1 = Fintype.card V
  rw [Fintype.card_subtype_compl (fun v : V => v = p),Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p⟩
  omega

theorem card_delete_edge [Fintype E] [DecidableEq V] (hp : G.degree p = 1) :
    Fintype.card (G.WithoutEdges p) + 1 = Fintype.card E := by
  rw [Fintype.card_subtype_compl (G.Incident p), Fintype.card_subtype]
  change Fintype.card E - G.degree p + 1 = Fintype.card E
  have hle : G.degree p ≤ Fintype.card E := by
    unfold degree
    exact (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
  omega

#print axioms OSP.Thrackle.PlaneGraph.deleteDrawing_thrackled
#print axioms OSP.Thrackle.PlaneGraph.delete_connected_leaf
end PlaneGraph
end OSP.Thrackle
