import FranklDiameter
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite

open Finset Function
namespace OSP.Frankl
namespace Bipartite
variable {ι α : Type*}

def graph (R : ι → α → Prop) : SimpleGraph (ι⊕α) where
  Adj := adj R
  symm := ⟨adj_symm R⟩
  loopless := ⟨adj_irrefl R⟩

theorem graph_no_left (R : ι → α → Prop) (x y : ι) : ¬ (graph R).Adj (.inl x) (.inl y) := id
theorem graph_no_right (R : ι → α → Prop) (x y : α) : ¬ (graph R).Adj (.inr x) (.inr y) := id

theorem stable_iff_graph_indep [DecidableEq ι] [DecidableEq α] (R : ι → α → Prop) (M : Finset (ι⊕α)) :
    Stable R M ↔ (graph R).IsIndepSet (M : Set (ι⊕α)) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · exact fun h _ hv _ hw _ => h _ hv _ hw
  · intro h v hv w hw
    by_cases he : v=w
    · subst w; exact adj_irrefl _ _
    · exact h hv hw he

theorem maxStable_iff_graph_maximal [DecidableEq ι] [DecidableEq α] (R : ι → α → Prop) (M : Finset (ι⊕α)) :
    MaxStable R M ↔ (graph R).IsIndepSet (M : Set (ι⊕α)) ∧
      ∀ N : Finset (ι⊕α), M ⊆ N → (graph R).IsIndepSet (N : Set (ι⊕α)) → N=M := by
  simp only [maxStable_iff_maximal,← stable_iff_graph_indep]

theorem graph_traversal {R : ι → α → Prop} {u v : ι⊕α} {k : ℕ} (h : WalkN R u v k) :
    ∃ p : (graph R).Walk u v, p.length=k := by
  induction h with
  | nil x => exact ⟨.nil,rfl⟩
  | cons ha hw ih =>
    obtain ⟨p,hp⟩ := ih
    have ha' : (graph R).Adj _ _ := ha
    refine ⟨.cons ha' p,?_⟩
    change p.length+1 = _
    rw [hp]

abbrev LeftShore : Set (ι⊕α) := Set.range Sum.inl
abbrev RightShore : Set (ι⊕α) := Set.range Sum.inr

theorem exact_bipartition (R : ι → α → Prop) :
    Disjoint (LeftShore : Set (ι⊕α)) RightShore ∧
      (LeftShore : Set (ι⊕α)) ∪ RightShore = Set.univ ∧
      ∀ u v, (graph R).Adj u v →
        (u∈(LeftShore : Set (ι⊕α)) ∧ v∈RightShore) ∨ (u∈RightShore ∧ v∈LeftShore) := by
  classical
  refine ⟨?_,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    cases hy
  · ext v
    cases v <;> simp
  · rintro (u|u) (v|v) h
    · exact h.elim
    · exact Or.inl ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    · exact Or.inr ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    · exact h.elim

theorem graph_shore_automorphisms {R : ι → α → Prop} (h : ShoreTransitive R) (e f : ι) :
    ∃ σ : graph R ≃g graph R, σ (Sum.inl e) = Sum.inl f ∧
      (∀ x : ι, σ (Sum.inl x) ∈ (LeftShore : Set (ι⊕α))) ∧
      (∀ y : α, σ (Sum.inr y) ∈ (RightShore : Set (ι⊕α))) := by
  obtain ⟨σ,τ,h,he⟩ := h e f
  let S : graph R ≃g graph R :=
    { toEquiv := σ.sumCongr τ
      map_rel_iff' := by
        rintro (u|u) (v|v)
        · rfl
        · exact he u v
        · exact he v u
        · rfl }
  exact ⟨S,by change Sum.inl (σ e)=Sum.inl f; rw [h],fun x => ⟨σ x,rfl⟩,fun y => ⟨τ y,rfl⟩⟩

section Finite
variable [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

noncomputable instance graphDecAdj (R : ι → α → Prop) : DecidableRel (graph R).Adj :=
  Classical.decRel _

theorem left_graph_degree (R : ι → α → Prop) (e : ι) :
    (graph R).degree (Sum.inl e) = (leftNeighbors R e).card := by
  classical
  have h : (graph R).neighborFinset (Sum.inl e) =
      (leftNeighbors R e).map Function.Embedding.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [graph, adj]
  simp only [SimpleGraph.degree,h,card_map]

theorem right_graph_degree (R : ι → α → Prop) (x : α) :
    (graph R).degree (Sum.inr x) = (rightNeighbors R x).card := by
  classical
  have h : (graph R).neighborFinset (Sum.inr x) =
      (rightNeighbors R x).map Function.Embedding.inl := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [graph, adj]
  simp only [SimpleGraph.degree,h,card_map]

theorem twin_graph_regular (R : ι → α → Prop) (a b : ℕ)
    (ha : ∀ e, (leftNeighbors R e).card=a)
    (hb : ∀ x, (rightNeighbors R x).card=b) :
    (graph (twin R a b)).IsRegularOfDegree (a*b) := by
  intro v
  rcases v with e|x
  · rw [left_graph_degree,twin_left_degree,ha]
  · rw [right_graph_degree,twin_right_degree,hb,mul_comm]

theorem graph_connected_diam {R : ι → α → Prop} [Nonempty (ι⊕α)] {t : ℕ}
    (ht : 2≤t) (h : Common t R) : (graph R).Connected ∧ (graph R).diam≤3 := by
  have hdiam : (graph R).ediam ≤ 3 := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    obtain ⟨k,hk,hw⟩ := diameter_three ht h u v
    obtain ⟨p,hp⟩ := graph_traversal hw
    exact p.edist_le.trans (by rw [hp]; exact_mod_cast hk)
  have ht' : (graph R).ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hdiam
  exact ⟨SimpleGraph.connected_of_ediam_ne_top ht',
    by rw [SimpleGraph.diam]; exact ENat.toNat_le_toNat hdiam (by simp)⟩

theorem graph_common_each_shore (R : ι → α → Prop) {t : ℕ} (h : Common t R) :
    (∀ E : Finset ι, E.Nonempty → E.card≤t → ∃ x : α, ∀ e∈E, (graph R).Adj (.inl e) (.inr x)) ∧
    (∀ X : Finset α, X.Nonempty → X.card≤t → ∃ e : ι, ∀ x∈X, (graph R).Adj (.inl e) (.inr x)) := h

end Finite

#print axioms stable_iff_graph_indep
#print axioms graph_shore_automorphisms
#print axioms twin_graph_regular
#print axioms graph_connected_diam
end Bipartite
end OSP.Frankl
