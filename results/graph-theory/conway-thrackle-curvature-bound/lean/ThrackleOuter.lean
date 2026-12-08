import ThrackleLeaf
import ThrackleBiregular

namespace OSP.Thrackle
open scoped BigOperators
universe u v

theorem PlaneGraph.degree_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) : (∑ v, G.degree v) = 2 * Fintype.card E := by
  simpa [mul_comm] using G.sum_degree_via_edges Finset.univ

theorem PlaneGraph.all_degree_two_edges {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (h : ∀ v, G.degree v = 2) :
    Fintype.card E = Fintype.card V := by
  have he := G.degree_sum
  have hs : (∑ v, G.degree v) = 2 * Fintype.card V := by simp [h,mul_comm]
  rw [hs] at he
  omega

theorem PlaneGraph.connected_zero_degree_edges {V E : Type*}
    [Fintype E] [DecidableEq V] (G : PlaneGraph V E) (hc : G.Connected)
    (p : V) (hp : G.degree p = 0) : Fintype.card E = 0 := by
  have hno (e : E) : ¬ G.Incident p e := by
    intro h
    have hh : e ∈ Finset.univ.filter (G.Incident p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hpos := Finset.card_pos.mpr ⟨e,hh⟩
    exact (Nat.ne_of_gt hpos) hp
  have hno_adj (q : V) : ¬ G.Adjacent p q := by
    rintro ⟨e,h|h⟩
    · exact hno e (Or.inl h.1)
    · exact hno e (Or.inr h.1)
  have hrev {a b : V} (q : Relation.ReflTransGen G.Adjacent a b) :
      Relation.ReflTransGen G.Adjacent b a := by
    induction q with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (G.adjacent_symm h)).trans ih
  have hone (w : V) : w = p := by
    obtain ⟨r,hr⟩ := hc
    have hpath := (hrev (hr p)).trans (hr w)
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h _ _ => exact (hno_adj _ h).elim
  exact Fintype.card_eq_zero_iff.mpr ⟨fun e => hno e (Or.inl (hone (G.left e)))⟩

def CountBranch (n m k : ℕ) : Prop :=
  (5*m : ℚ) ≤ 6*n ∨ (206*m : ℚ) + 265*k ≤ 256*n

def CoreBound : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing) (k : ℕ),
    D.Thrackled → G.Connected → (k = 1 ∨ (k = 2 ∧ G.Bipartite)) →
    (∀ v, 2 ≤ G.degree v) → (∃ v, 3 ≤ G.degree v) →
    CountBranch (Fintype.card V) (Fintype.card E) k

theorem connected_from_core (hcore : CoreBound.{u,v})
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing) (k : ℕ)
    (hd : D.Thrackled) (hc : G.Connected)
    (hk : k = 1 ∨ (k = 2 ∧ G.Bipartite)) :
    CountBranch (Fintype.card V) (Fintype.card E) k := by
  classical
  let Q (n : ℕ) :=
    ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
      (G : PlaneGraph V E) (D : G.Drawing),
      Fintype.card V = n → D.Thrackled → G.Connected →
      (k = 1 ∨ (k = 2 ∧ G.Bipartite)) →
      CountBranch (Fintype.card V) (Fintype.card E) k
  have hQ (n : ℕ) : Q n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W J _ _ _ H D hn hd hc hk
      by_cases hmin : ∀ w, 2 ≤ H.degree w
      · by_cases ht : ∃ w, 3 ≤ H.degree w
        · exact hcore H D k hd hc hk hmin ht
        · have htwo : ∀ w, H.degree w = 2 := by
            intro w
            have hm := hmin w
            have hhi : ¬ 3 ≤ H.degree w := fun h => ht ⟨w,h⟩
            omega
          have he := H.all_degree_two_edges htwo
          left
          rw [he]
          have hnon : 0 ≤ (Fintype.card W : ℚ) := by positivity
          linarith
      · push Not at hmin
        obtain ⟨p,hp⟩ := hmin
        by_cases hp0 : H.degree p = 0
        · left
          simp [H.connected_zero_degree_edges hc p hp0]
        · have hp1 : H.degree p = 1 := by omega
          have hv := PlaneGraph.card_delete_vertex p
          have he := H.card_delete_edge p hp1
          have hlt : Fintype.card (PlaneGraph.WithoutVertex p) < n := by omega
          have hk' : k = 1 ∨ (k = 2 ∧ (H.deleteVertex p).Bipartite) := hk.imp_right (fun h => ⟨h.1,H.delete_bipartite p h.2⟩)
          have hsm := ih _ hlt (H.deleteVertex p) (H.deleteDrawing p D) rfl
            (H.deleteDrawing_thrackled p D hd) (H.delete_connected_leaf p hc hp1) hk'
          have hrestore := bound_restore_leaves _ _ (k : ℚ) 1 (by norm_num) hsm
          have hv' : (Fintype.card (PlaneGraph.WithoutVertex p) : ℚ)+1 =
              (Fintype.card W : ℚ) := by exact_mod_cast hv
          have he' : (Fintype.card (H.WithoutEdges p) : ℚ)+1 =
              (Fintype.card J : ℚ) := by exact_mod_cast he
          rw [hv',he'] at hrestore
          exact hrestore
  exact hQ _ G D rfl hd hc hk

#print axioms OSP.Thrackle.connected_from_core
end OSP.Thrackle
