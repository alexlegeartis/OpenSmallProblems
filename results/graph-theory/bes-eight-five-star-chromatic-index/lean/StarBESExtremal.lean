import StarBESHypergraph
import Mathlib.Data.Finset.Lattice.Fold
namespace OSP.StarBES
open Finset
open scoped Classical
noncomputable section

def f35 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter BESFree).sup Finset.card

theorem map_hypergraph_free {X Y : Type} (e : X ↪ Y) (H : Finset (Finset X))
    (h : BESFree H) : BESFree (H.map ⟨Finset.map e,Finset.map_injective e⟩) := by
  let phi : Finset X ↪ Finset Y := ⟨Finset.map e,Finset.map_injective e⟩
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hx
    change (s.map e).card=3
    rw [card_map,h.1 s hs]
  · intro B hB h5
    let R := H.filter (fun A => phi A∈B)
    have hEq : R.map phi=B := by
      ext a
      constructor
      · intro hh
        obtain ⟨s,hs,rfl⟩ := mem_map.mp hh
        exact (mem_filter.mp hs).2
      · intro hh
        obtain ⟨s,hs,rfl⟩ := mem_map.mp (hB hh)
        exact mem_map.mpr ⟨s,mem_filter.mpr ⟨hs,hh⟩,rfl⟩
    have hR : R.card=5 := by rw [← card_map (f:=phi),hEq,h5]
    suffices he : (B.biUnion id) = (R.biUnion id).map e by
      rw [he,card_map]
      exact h.2 R (filter_subset _ _) hR
    rw [← hEq]
    ext v
    constructor
    · intro hv
      obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hA
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨w,mem_biUnion.mpr ⟨a,ha,hw⟩,rfl⟩
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      obtain ⟨a,ha,hwa⟩ := mem_biUnion.mp hw
      exact mem_biUnion.mpr ⟨phi a,mem_map_of_mem _ ha,mem_map_of_mem _ hwa⟩

theorem le_extremal {V : Type} [Fintype V] (H : Finset (Finset V)) (hH : BESFree H) :
    H.card ≤ f35 (Fintype.card V) := by
  let e := (Fintype.equivFin V).toEmbedding
  let J := H.map ⟨Finset.map e,Finset.map_injective e⟩
  have hJ : BESFree J := map_hypergraph_free e H hH
  rw [← card_map (f:=⟨Finset.map e,Finset.map_injective e⟩)]
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ J,hJ⟩)

theorem bipartite_extremal {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (A : Finset (Trip X Y Z)) (hL : LinearIn A.toList) (hS : StarOn A.toList) :
    A.card ≤ f35 (Fintype.card X+Fintype.card Y+Fintype.card Z) := by
  have H := le_extremal (encode A) (encode_free A hL hS)
  rw [encode_card,Fintype.card_sum,Fintype.card_sum,← Nat.add_assoc] at H
  exact H

#print axioms bipartite_extremal
end
end OSP.StarBES
