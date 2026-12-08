import ThrackleOuter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum

namespace OSP.Thrackle
namespace PlaneGraph
open scoped BigOperators
universe u v
variable {V E : Type*} (G : PlaneGraph V E)

theorem path_symm {r s : V} (h : Relation.ReflTransGen G.Adjacent r s) :
    Relation.ReflTransGen G.Adjacent s r := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (G.adjacent_symm h)).trans ih

def reachSetoid : Setoid V where
  r := Relation.ReflTransGen G.Adjacent
  iseqv := ⟨fun _ => .refl, G.path_symm, fun h₁ h₂ => h₁.trans h₂⟩

abbrev Components := Quotient G.reachSetoid
def componentOf (x : V) : G.Components := Quotient.mk G.reachSetoid x
def componentEdge (e : E) : G.Components := G.componentOf (G.left e)

theorem right_component (e : E) : G.componentOf (G.right e) = G.componentEdge e := by
  apply Quotient.sound
  exact Relation.ReflTransGen.single (G.adjacent_symm ⟨e,Or.inl ⟨rfl,rfl⟩⟩)

abbrev PartV (c : G.Components) := {x : V // G.componentOf x = c}
abbrev PartE (c : G.Components) := {e : E // G.componentEdge e = c}

def part (c : G.Components) : PlaneGraph (G.PartV c) (G.PartE c) where
  left := fun e => ⟨G.left e,e.property⟩
  right := fun e => ⟨G.right e,(G.right_component e).trans e.property⟩
  noLoops := fun e h => G.noLoops e (congrArg Subtype.val h)
  noParallel := by
    intro e f h
    apply Subtype.ext
    apply G.noParallel
    rcases h with h|h
    · exact Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
    · exact Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩

theorem part_incident (c : G.Components) (x : G.PartV c) (e : G.PartE c) :
    (G.part c).Incident x e ↔ G.Incident x.val e.val := by
  change (_ = x ∨ _ = x) ↔ _
  simp only [Subtype.ext_iff, PlaneGraph.Incident]
  rfl

def partDrawing (c : G.Components) (D : G.Drawing) : (G.part c).Drawing where
  point := ⟨fun x => D.point x.val, D.point.injective.comp Subtype.val_injective⟩
  arc := fun e => D.arc e
  simple := fun e => D.simple e
  start := fun e => D.start e
  finish := fun e => D.finish e
  no_vertex_interior := by
    intro e x h
    exact (G.part_incident c x e).mpr (D.no_vertex_interior e x h)

theorem part_thrackled (c : G.Components) (D : G.Drawing) (h : D.Thrackled) :
    (G.partDrawing c D).Thrackled := by
  intro e f hef
  have hn : e.val ≠ f.val := fun h => hef (Subtype.ext h)
  rcases h e f hn with he | he
  · rcases he with ⟨x,hx,hy,hs⟩
    have hc : G.componentOf x = c := by
      rcases hx with hx|hx
      · exact ((congrArg G.componentOf hx).symm.trans e.property)
      · exact ((congrArg G.componentOf hx).symm.trans ((G.right_component e).trans e.property))
    exact Or.inl ⟨⟨x,hc⟩,(G.part_incident c _ _).mpr hx,
      (G.part_incident c _ _).mpr hy,hs⟩
  · exact Or.inr ⟨fun x hh => he.1 x.val ⟨(G.part_incident c _ _).mp hh.1,
      (G.part_incident c _ _).mp hh.2⟩,he.2⟩

theorem part_bipartite (c : G.Components) (h : G.Bipartite) : (G.part c).Bipartite := by
  obtain ⟨f,hf⟩ := h
  exact ⟨fun x => f x,fun e => hf e⟩

theorem part_connected (c : G.Components) : (G.part c).Connected := by
  have hsurj : Function.Surjective G.componentOf := Quotient.mk_surjective
  obtain ⟨r,hr⟩ := hsurj c
  refine ⟨⟨r,hr⟩,fun w => ?_⟩
  have hp : Relation.ReflTransGen G.Adjacent r w.val := Quotient.exact (hr.trans w.property.symm)
  have aux (x : V) (p : Relation.ReflTransGen G.Adjacent r x) :
      ∀ hx : G.componentOf x = c, Relation.ReflTransGen (G.part c).Adjacent ⟨r,hr⟩ ⟨x,hx⟩ := by
    induction p with
    | refl =>
      intro hx
      exact .refl
    | @tail y z p h ih =>
      intro hz
      have hy : G.componentOf y = c :=
        (Quotient.sound (Relation.ReflTransGen.single h)).trans hz
      refine (ih hy).tail ?_
      rcases h with ⟨e,he|he⟩
      · have hc : G.componentEdge e = c := (congrArg G.componentOf he.1).trans hy
        exact ⟨⟨e,hc⟩,Or.inl ⟨Subtype.ext he.1,Subtype.ext he.2⟩⟩
      · have hc : G.componentEdge e = c := (congrArg G.componentOf he.2).trans hz
        exact ⟨⟨e,hc⟩,Or.inr ⟨Subtype.ext he.1,Subtype.ext he.2⟩⟩
  exact aux w.val hp w.property

end PlaneGraph

theorem arbitrary_from_core (hcore : CoreBound.{u,v})
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing) (k : ℕ) (hd : D.Thrackled)
    (hk : k = 1 ∨ (k = 2 ∧ G.Bipartite)) :
    CountBranch (Fintype.card V) (Fintype.card E) k := by
  classical
  letI : Fintype G.Components := Fintype.ofFinite _
  letI (c : G.Components) : Fintype (G.PartV c) := Fintype.ofFinite _
  letI (c : G.Components) : Fintype (G.PartE c) := Fintype.ofFinite _
  let n (c : G.Components) := Fintype.card (G.PartV c)
  let m (c : G.Components) := Fintype.card (G.PartE c)
  have hn : (∑ c, n c) = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.componentOf)
  have hm : (∑ c, m c) = Fintype.card E := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.componentEdge)
  have hb (c : G.Components) : CountBranch (n c) (m c) k :=
    connected_from_core hcore (G.part c) (G.partDrawing c D) k (G.part_thrackled c D hd)
      (G.part_connected c) (hk.imp_right fun h => ⟨h.1,G.part_bipartite c h.2⟩)
  have hsum := bound_components Finset.univ (fun c => (n c : ℚ)) (fun c => (m c : ℚ))
    k (by positivity) (fun c _ => by positivity) (fun c _ => hb c)
  have hn' : (∑ c, (n c : ℚ)) = (Fintype.card V : ℚ) := by exact_mod_cast hn
  have hm' : (∑ c, (m c : ℚ)) = (Fintype.card E : ℚ) := by exact_mod_cast hm
  rwa [hn',hm'] at hsum

theorem thrackle_floor_from_core (hcore : CoreBound.{u,v})
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing) (k : ℕ) (hd : D.Thrackled)
    (hk : k = 1 ∨ (k = 2 ∧ G.Bipartite)) :
    (Fintype.card E : ℤ) ≤ ⌊max ((6 * Fintype.card V : ℚ)/5)
      (((256 * Fintype.card V : ℚ)-265*k)/206)⌋ :=
  bound_floor _ _ _ (arbitrary_from_core hcore G D k hd hk)

#print axioms OSP.Thrackle.thrackle_floor_from_core
end OSP.Thrackle
