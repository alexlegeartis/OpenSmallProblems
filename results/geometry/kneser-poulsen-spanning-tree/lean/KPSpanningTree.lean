import KPVolume
import Mathlib.Combinatorics.SimpleGraph.Acyclic
namespace OSP.KP
open Set
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tightGraph (P Q : ι→E) : SimpleGraph ι where
  Adj i j := i≠j ∧ tight P Q i j
  symm := ⟨fun i j h => ⟨h.1.symm,tight_symm P Q h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

lemma tightGraph_reach (P Q : ι→E) (o j : ι)
    (h : Relation.ReflTransGen (tight P Q) o j) : (tightGraph P Q).Reachable o j := by
  classical
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail i j _ e hi =>
    by_cases he : i=j
    · simpa [←he] using hi
    · exact hi.trans (SimpleGraph.Adj.reachable ⟨he,e⟩)

lemma tightConnected_iff_graph (o : ι) (P Q : ι→E) :
    tightConnected P Q o ↔ (tightGraph P Q).Connected := by
  constructor
  · intro h
    exact (SimpleGraph.connected_iff_exists_forall_reachable (tightGraph P Q)).mpr
      ⟨o, fun j => tightGraph_reach P Q o j (h j)⟩
  · intro h j
    have hx := ((tightGraph P Q).reachable_iff_reflTransGen o j).mp (h o j)
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact ih.tail e.2

theorem extreme_iff_connected_graph [Nontrivial E] (o : ι) (P Q : ι→E)
    (hq : Q∈anchored o P) : midpointExtreme (anchored o P) Q ↔ (tightGraph P Q).Connected :=
  (extreme_iff_tightConnected o P Q hq).trans (tightConnected_iff_graph o P Q)

theorem kp_spanning_tree {d : ℕ} (hd : 0<d) (o : ι) (P Q : ι→Space d) (r : ι→ℝ)
    (hr : ∀ i,0<r i) (hP : 0 < intersectionVolume P r) (hQ : contraction P Q)
    (hK : OnePointKirszbraun ι d) (hBM : EuclideanBrunnMinkowski d) :
    ∃ T∈anchored o P, ∃ G : SimpleGraph ι,
      G.IsTree ∧ G≤tightGraph P T ∧ intersectionVolume T r ≤ intersectionVolume Q r := by
  obtain ⟨T,hT,hconn,hvol⟩ := kp_spanning_tree_connected hd o P Q r hr hP hQ hK hBM
  obtain ⟨G,hG,hTree⟩ := ((tightConnected_iff_graph o P T).mp hconn).exists_isTree_le
  exact ⟨T,hT,G,hTree,hG,hvol⟩

theorem kp_reduction_to_tree {d : ℕ} (hd : 0<d) (o : ι) (P Q : ι→Space d) (r : ι→ℝ)
    (hr : ∀ i,0<r i) (hQ : contraction P Q)
    (hK : OnePointKirszbraun ι d) (hBM : EuclideanBrunnMinkowski d)
    (htree : ∀ T∈anchored o P, ∀ G : SimpleGraph ι, G.IsTree → G≤tightGraph P T →
      intersectionVolume P r ≤ intersectionVolume T r) :
    intersectionVolume P r ≤ intersectionVolume Q r := by
  by_cases hP : 0 < intersectionVolume P r
  · obtain ⟨T,hT,G,hG,hsub,hvol⟩ := kp_spanning_tree hd o P Q r hr hP hQ hK hBM
    exact (htree T hT G hG hsub).trans hvol
  · exact (le_of_not_gt hP).trans (zero_le)

#print axioms kp_spanning_tree
#print axioms kp_reduction_to_tree
#print axioms extreme_iff_connected_graph
end
end OSP.KP
