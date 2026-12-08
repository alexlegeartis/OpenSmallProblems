import ThrackleGapUniqueness
import ThracklePatchComponents
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Homeomorph.Defs

namespace OSP.Thrackle

structure PlaneGraph (V E : Type*) where
  left : E → V
  right : E → V
  noLoops : ∀ e, left e ≠ right e
  noParallel : ∀ e f, ((left e = left f ∧ right e = right f) ∨
      (left e = right f ∧ right e = left f)) → e = f

namespace PlaneGraph
variable {V E : Type*} (G : PlaneGraph V E)

def Incident (v : V) (e : E) : Prop := G.left e = v ∨ G.right e = v

def Adjacent (v w : V) : Prop := EdgeAdjacent G.left G.right v w

theorem adjacent_symm : Symmetric G.Adjacent := by
  intro v w h
  obtain ⟨e,h|h⟩ := h
  · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩

instance incidentDecidable [DecidableEq V] (v : V) : DecidablePred (G.Incident v) :=
  fun e => inferInstanceAs (Decidable (G.left e = v ∨ G.right e = v))

def degree [Fintype E] [DecidableEq V] (v : V) : ℕ :=
  (Finset.univ.filter (G.Incident v)).card

def Connected : Prop := ∃ v, ∀ w, Relation.ReflTransGen G.Adjacent v w

def Bipartite : Prop := ∃ color : V → Bool, ∀ e, color (G.left e) ≠ color (G.right e)

abbrev Plane := ℝ × ℝ
abbrev RealInterval := Set.Icc (0 : ℝ) 1

def straightX : Set Plane := {p | p.2 = 0}
def straightY : Set Plane := {p | p.1 = 0}

/-- Actual proper interior crossing: local simultaneous straightening
    in a planar topological chart. -/
def CrossAt (A B : Set Plane) (p : Plane) : Prop :=
  ∃ (U W : Set Plane) (_ : IsOpen U) (_ : IsOpen W) (hp : p ∈ U) (h0 : (0 : Plane) ∈ W)
      (e : U ≃ₜ W), e ⟨p,hp⟩ = ⟨0,h0⟩ ∧
      (∀ x : U, x.val ∈ A ↔ (e x).val ∈ straightX) ∧
      (∀ x : U, x.val ∈ B ↔ (e x).val ∈ straightY)

/-- Vertices at distinct points, edges simple compact arcs, and exactly the
    topological crossings used by Filković and Song. -/
structure Drawing (G : PlaneGraph V E) where
  point : V ↪ Plane
  arc : E → ContinuousMap RealInterval Plane
  simple : ∀ e, Function.Injective (arc e)
  start : ∀ e, arc e ⟨0,by norm_num⟩ = point (G.left e)
  finish : ∀ e, arc e ⟨1,by norm_num⟩ = point (G.right e)
  no_vertex_interior : ∀ e v, point v ∈ Set.range (arc e) → G.Incident v e

def Drawing.Thrackled {G : PlaneGraph V E} (D : G.Drawing) : Prop :=
  ∀ e f, e ≠ f →
    ((∃ v, G.Incident v e ∧ G.Incident v f ∧
      Set.range (D.arc e) ∩ Set.range (D.arc f) = {D.point v}) ∨
    ((∀ v, ¬(G.Incident v e ∧ G.Incident v f)) ∧
      ∃ p, Set.range (D.arc e) ∩ Set.range (D.arc f) = {p} ∧
        CrossAt (Set.range (D.arc e)) (Set.range (D.arc f)) p))

end PlaneGraph

section Ribbon
variable {V E F : Type*} [DecidableEq V] [Fintype E]

/-- A genuine finite signed ribbon/cellular incidence object. Edge-side pairs
    are not required to reverse direction, so nonorientable surfaces are
    included. Each angular corner appears exactly once on a facial walk. -/
structure Ribbon (G : PlaneGraph V E) (F : Type*) where
  len : F → ℕ
  positive : ∀ f, 0 < len f
  vertex : (f : F) → ZMod (len f) → V
  edge : (f : F) → ZMod (len f) → E
  joins : ∀ f k, ((G.left (edge f k) = vertex f k ∧
      G.right (edge f k) = vertex f (k+1)) ∨
      (G.right (edge f k) = vertex f k ∧
      G.left (edge f k) = vertex f (k+1)))
  other : (Σ f, ZMod (len f)) → (Σ f, ZMod (len f))
  other_involution : Function.Involutive other
  other_fixed_free : ∀ s, other s ≠ s
  other_edge_fiber : ∀ s t, edge s.1 s.2 = edge t.1 t.2 ↔ s = t ∨ s = other t
  edge_appears : ∀ e, ∃ s : Σ f, ZMod (len f), edge s.1 s.2 = e
  rays : (v : V) → ZMod (G.degree v) ≃ {e : E // G.Incident v e}
  corners : (Σ f, ZMod (len f)) ≃ (Σ v, ZMod (G.degree v))
  corner_vertex : ∀ f k, (corners ⟨f,k⟩).1 = vertex f k
  corner_rays : ∀ f k,
    let h := corners ⟨f,k⟩
    ((edge f (k-1) = (rays h.1 h.2).val ∧ edge f k = (rays h.1 (h.2+1)).val) ∨
     (edge f k = (rays h.1 h.2).val ∧ edge f (k-1) = (rays h.1 (h.2+1)).val))

namespace Ribbon
variable {G : PlaneGraph V E} (R : Ribbon G F)

abbrev Side := Σ f, ZMod (R.len f)
def edgeAt (s : R.Side) : E := R.edge s.1 s.2
def opposite (s : R.Side) : F := (R.other s).1

def SecAt (s : R.Side) (v : V) : Prop := R.vertex s.1 s.2 = v

def SecEdges [DecidableEq E] (s : R.Side) : Finset E := {R.edge s.1 (s.2-1),R.edgeAt s}

def DualConn : Prop := ∃ f, ∀ g,
  Relation.ReflTransGen (fun f₁ f₂ => ∃ k : ZMod (R.len f₁), R.opposite ⟨f₁,k⟩ = f₂) f g

end Ribbon
end Ribbon
end OSP.Thrackle
