import ThrackleRibbon
import ThrackleCharges

namespace OSP.Thrackle
open scoped BigOperators

theorem PlaneGraph.sum_degree_via_edges {V E : Type*} [DecidableEq V] [Fintype E]
    (G : PlaneGraph V E) (S : Finset V) :
    (∑ v ∈ S, G.degree v) =
      ∑ e : E, ((if G.left e ∈ S then 1 else 0) + (if G.right e ∈ S then 1 else 0)) := by
  classical
  have h₁ (v : V) :
      G.degree v = ∑ e : E, ((if G.left e = v then 1 else 0) +
        (if G.right e = v then 1 else 0)) := by
    unfold PlaneGraph.degree
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hl := G.noLoops e
    by_cases ha : G.left e = v <;> by_cases hb : G.right e = v
    · exact (hl (ha.trans hb.symm)).elim
    all_goals simp [PlaneGraph.Incident,ha,hb]
  simp only [h₁]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  have h (v : V) : (∑ x ∈ S, if v = x then (1:ℕ) else 0) = if v ∈ S then 1 else 0 := by
    simp [eq_comm]
  rw [h,h]

theorem PlaneGraph.closed_biregular_ratio {V E : Type*} [DecidableEq V] [Fintype E] [Fintype V]
    (G : PlaneGraph V E)
    (hv : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (h : ∀ e, (G.degree (G.left e) = 2 ∧ G.degree (G.right e) = 3) ∨
      (G.degree (G.left e) = 3 ∧ G.degree (G.right e) = 2)) :
    5 * Fintype.card E = 6 * Fintype.card V := by
  classical
  let L := Finset.univ.filter (fun v : V => G.degree v = 2)
  let H := Finset.univ.filter (fun v : V => G.degree v = 3)
  have h2 : 2*L.card = Fintype.card E := by
    have he := G.sum_degree_via_edges L
    have hL : (∑ v ∈ L, G.degree v) = 2*L.card := by
      calc
        _ = ∑ v ∈ L, (2:ℕ) := Finset.sum_congr rfl (by
          intro x hx
          exact (Finset.mem_filter.mp hx).2)
        _ = _ := by simp [mul_comm]
    rw [hL] at he
    calc
      _ = _ := he
      _ = ∑ _e : E, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro e _
        rcases h e with hh | hh <;> simp [L,hh.1,hh.2]
      _ = _ := by simp
  have h3 : 3*H.card = Fintype.card E := by
    have he := G.sum_degree_via_edges H
    have hH : (∑ v ∈ H, G.degree v) = 3*H.card := by
      calc
        _ = ∑ v ∈ H, (3:ℕ) := Finset.sum_congr rfl (by
          intro x hx
          exact (Finset.mem_filter.mp hx).2)
        _ = _ := by simp [mul_comm]
    rw [hH] at he
    calc
      _ = _ := he
      _ = ∑ _e : E, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro e _
        rcases h e with hh | hh <;> simp [H,hh.1,hh.2]
      _ = _ := by simp
  have hpart : L ∪ H = (Finset.univ : Finset V) := by
    ext v
    simp [L,H,hv v]
  have hdis : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro v hl hh
    have hl' := (Finset.mem_filter.mp hl).2
    have hh' := (Finset.mem_filter.mp hh).2
    omega
  have ht := Finset.card_union_of_disjoint hdis
  rw [hpart, Finset.card_univ] at ht
  omega

#print axioms OSP.Thrackle.PlaneGraph.sum_degree_via_edges
#print axioms OSP.Thrackle.PlaneGraph.closed_biregular_ratio
end OSP.Thrackle
