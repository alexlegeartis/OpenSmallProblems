import ThracklePhysicalUnique
import Mathlib.Data.List.Nodup

namespace OSP.Thrackle
open scoped BigOperators

def octAdj (x y : ZMod 8) : Prop := y = x+1 ∨ x = y+1
instance : DecidableRel octAdj := fun x y => inferInstanceAs (Decidable (y=x+1 ∨ x=y+1))

def octArc (x y : ZMod 8) : List (ZMod 8) :=
  let d := (y-x).val
  if d ≤ 4 then (List.range (d+1)).map fun i => x+(i : ℕ)
  else (List.range (9-d)).map fun i => x-(i : ℕ)

set_option maxRecDepth 2000 in
private theorem octArc_spec (x y : ZMod 8) :
    (octArc x y).head? = some x ∧ (octArc x y).getLast? = some y ∧
    (octArc x y).Nodup ∧ (octArc x y).length ≤ 5 ∧ (octArc x y).IsChain octAdj := by
  fin_cases x <;> fin_cases y <;> decide

private def octCycle : List (ZMod 8) := [0,1,2,3,4,5,6,7]

private theorem octCycle_nodup : octCycle.Nodup := by decide
private theorem octCycle_closed : (octCycle ++ [0]).IsChain octAdj := by decide
private theorem octCycle_mem (x : ZMod 8) : x ∈ octCycle := by fin_cases x <;> repeat' first | apply List.Mem.head | apply List.Mem.tail

private theorem zmodCast_add_one {n : ℕ} (h : n = 8) (x : ZMod 8) :
    let e : ZMod 8 ≃ ZMod n := Equiv.cast (congrArg ZMod h.symm)
    e (x+1) = e x+1 := by
  subst n
  rfl

namespace Ribbon
variable {V E F : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : PlaneGraph V E} (R : Ribbon G F)

structure OctagonChart (f : F) where
  len_eq : R.len f = 8
  inj : Function.Injective (R.vertex f)

theorem octagon_model {f : F} (A : R.OctagonChart f) :
    ∃ O : Octagon V, (∀ v, v ∈ O.vertices ↔ v ∈ Set.range (R.vertex f)) ∧
      (∀ x y hx hy, (O.arc x y hx hy).IsChain G.Adjacent) ∧
      ∃ C : CycleWitness G.Adjacent, C.support = O.vertices := by
  classical
  let e : ZMod 8 ≃ ZMod (R.len f) := Equiv.cast (by rw [A.len_eq])
  let φ : ZMod 8 ↪ V := ⟨fun z => R.vertex f (e z), A.inj.comp e.injective⟩
  let vertices : Finset V := Finset.univ.map φ
  have hvers (v : V) : v ∈ vertices ↔ v ∈ Set.range (R.vertex f) := by
    simp only [vertices,Finset.mem_map,Finset.mem_univ,true_and,Set.mem_range]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨e z,hz⟩
    · rintro ⟨z,hz⟩
      refine ⟨e.symm z,?_⟩
      change R.vertex f (e (e.symm z)) = v
      rw [e.apply_symm_apply,hz]
  have hadj (x y : ZMod 8) (h : octAdj x y) : G.Adjacent (φ x) (φ y) := by
    have he (a : ZMod 8) : e (a+1) = e a+1 := zmodCast_add_one A.len_eq a
    have hf (x : ZMod 8) : G.Adjacent (φ x) (φ (x+1)) := by
      change G.Adjacent (R.vertex f (e x)) (R.vertex f (e (x+1)))
      rw [he]
      exact ⟨R.edge f (e x),R.joins f (e x)⟩
    rcases h with rfl|rfl
    · exact hf x
    · exact G.adjacent_symm (hf y)
  let lift (x : V) (hx : x ∈ vertices) : ZMod 8 :=
    Classical.choose (Finset.mem_map.mp hx)
  have hlift (x : V) (hx : x ∈ vertices) : φ (lift x hx) = x :=
    (Classical.choose_spec (Finset.mem_map.mp hx)).2
  let arc (x y : V) (hx : x ∈ vertices) (hy : y ∈ vertices) :=
    (octArc (lift x hx) (lift y hy)).map φ
  have harc (x y : V) (hx : x ∈ vertices) (hy : y ∈ vertices) :=
    octArc_spec (lift x hx) (lift y hy)
  let O : Octagon V :=
    { vertices := vertices
      card_vertices := by simp [vertices,ZMod.card]
      arc := arc
      arc_head := by intro x y hx hy; simp [arc,(harc x y hx hy).1,hlift]
      arc_last := by intro x y hx hy; simp [arc,(harc x y hx hy).2.1,hlift]
      arc_mem := by
        intro x y hx hy z hz
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
        exact Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩
      arc_nodup := fun x y hx hy => (harc x y hx hy).2.2.1.map φ.injective
      arc_short := by intro x y hx hy; simpa [arc] using (harc x y hx hy).2.2.2.1 }
  refine ⟨O,hvers,fun x y hx hy => List.isChain_map_of_isChain φ hadj (harc x y hx hy).2.2.2.2,?_⟩
  let tail : List (ZMod 8) := [1,2,3,4,5,6,7]
  have htail : (0 : ZMod 8) :: tail = octCycle := rfl
  let C : CycleWitness G.Adjacent :=
    { start := φ 0
      tail := tail.map φ
      len := by simp [tail]
      nodup := by simpa [← List.map_cons,htail] using octCycle_nodup.map φ.injective
      walk := by
        have hw := List.isChain_map_of_isChain φ hadj octCycle_closed
        simpa [← htail] using hw }
  refine ⟨C,?_⟩
  ext x
  change x ∈ (C.start :: C.tail).toFinset ↔ x ∈ vertices
  simp only [C, ← List.map_cons, htail, List.mem_toFinset, List.mem_map, vertices, Finset.mem_map]
  simp [octCycle_mem]

noncomputable def octagonData
    (hsimple : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f)) :
    OctagonData R := by
  classical
  let h (f : F) (hf : R.IsOctagon f) := R.octagon_model ⟨hf,hsimple f hf⟩
  let O (f : F) (hf : R.IsOctagon f) := Classical.choose (h f hf)
  have hO (f : F) (hf : R.IsOctagon f) := Classical.choose_spec (h f hf)
  exact ⟨O, fun f hf v => (hO f hf).1 v, fun f hf => (hO f hf).2.2, fun f hf => (hO f hf).2.1⟩

#print axioms OSP.Thrackle.Ribbon.octagon_model
end Ribbon
end OSP.Thrackle
