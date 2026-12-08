import FranklGraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite

open Finset
open Function hiding graph
namespace OSP.Frankl
namespace Bipartite
variable {ι α : Type*}

theorem graph_bipartite_with (R : ι → α → Prop) :
    (graph R).IsBipartiteWith (LeftShore : Set (ι⊕α)) (RightShore : Set (ι⊕α)) :=
  ⟨(exact_bipartition R).1,(exact_bipartition R).2.2⟩

theorem graph_bipartite (R : ι → α → Prop) : (graph R).IsBipartite :=
  (graph_bipartite_with R).isBipartite

section
variable [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

noncomputable def edgesOf (R : ι → α → Prop) : ι → Finset α := leftNeighbors R

theorem incidence_edgesOf (R : ι → α → Prop) : incidence (edgesOf R) = R := by
  ext e x
  exact mem_leftNeighbors

/-- Mapping a stable set along the literal shore-swap graph isomorphism. -/
def swapSet (M : Finset (ι⊕α)) : Finset (α⊕ι) :=
  M.map (Equiv.sumComm ι α).toEmbedding

@[simp] theorem swapSet_mem (M : Finset (ι⊕α)) (v : ι⊕α) :
    (Equiv.sumComm ι α) v ∈ swapSet M ↔ v∈M :=
  by simp [swapSet,Finset.mem_map_equiv]

@[simp] theorem swapSet_swapSet (M : Finset (ι⊕α)) : swapSet (swapSet M) = M := by
  ext v
  change _ ↔ _
  have h := swapSet_mem (swapSet M) ((Equiv.sumComm ι α) v)
  have hh := h.trans (swapSet_mem M v)
  cases v <;> exact hh

theorem transpose_adj (R : ι → α → Prop) (u v : ι⊕α) :
    adj (flip R) ((Equiv.sumComm ι α) u) ((Equiv.sumComm ι α) v) ↔ adj R u v := by
  cases u <;> cases v <;> rfl

theorem swapSet_maxStable (R : ι → α → Prop) (M : Finset (ι⊕α)) (h : MaxStable R M) :
    MaxStable (flip R) (swapSet M) := by
  refine ⟨?_,?_⟩
  · intro x hx y hy ha
    obtain ⟨u,rfl⟩ := (Equiv.sumComm ι α).surjective x
    obtain ⟨v,rfl⟩ := (Equiv.sumComm ι α).surjective y
    exact h.1 _ ((swapSet_mem ..).mp hx) _ ((swapSet_mem ..).mp hy) ((transpose_adj ..).mp ha)
  · intro x hx
    obtain ⟨u,rfl⟩ := (Equiv.sumComm ι α).surjective x
    have hn : u∉M := fun hu => hx ((swapSet_mem ..).mpr hu)
    obtain ⟨v,hv,ha⟩ := h.2 u hn
    exact ⟨(Equiv.sumComm ι α) v,(swapSet_mem ..).mpr hv,(transpose_adj ..).mpr ha⟩

theorem swapSet_count (R : ι → α → Prop) (x : ι⊕α) :
    countContaining (maxStableFamily R) x =
      countContaining (maxStableFamily (flip R)) ((Equiv.sumComm ι α) x) := by
  classical
  apply card_bij (fun M _ => swapSet M)
  · intro M hM
    exact mem_filter.mpr ⟨(mem_maxStableFamily ..).mpr (swapSet_maxStable R M
      ((mem_maxStableFamily ..).mp (mem_filter.mp hM).1)),(swapSet_mem ..).mpr (mem_filter.mp hM).2⟩
  · intro M _ N _ h
    have h' := congrArg (swapSet (ι:=α) (α:=ι)) h
    simpa only [swapSet_swapSet] using h'
  · intro N hN
    refine ⟨swapSet N,mem_filter.mpr ⟨?_,?_⟩,swapSet_swapSet N⟩
    · exact (mem_maxStableFamily ..).mpr (swapSet_maxStable (flip R) N
        ((mem_maxStableFamily ..).mp (mem_filter.mp hN).1))
    · have he := (swapSet_mem N ((Equiv.sumComm ι α) x)).mpr (mem_filter.mp hN).2
      cases x <;> exact he

theorem swapSet_family_card (R : ι → α → Prop) :
    (maxStableFamily R).card = (maxStableFamily (flip R)).card := by
  classical
  apply card_bij (fun M _ => swapSet M)
  · intro M hM
    exact (mem_maxStableFamily ..).mpr (swapSet_maxStable R M ((mem_maxStableFamily ..).mp hM))
  · intro M _ N _ h
    simpa only [swapSet_swapSet] using congrArg (swapSet (ι:=α) (α:=ι)) h
  · intro N hN
    exact ⟨swapSet N,(mem_maxStableFamily ..).mpr
      (swapSet_maxStable (flip R) N ((mem_maxStableFamily ..).mp hN)),swapSet_swapSet N⟩

end
end Bipartite

/-- All genuinely nontrivial finite union-closed families, including those initially
not containing the empty set. A witnessing element must lie in the union. -/
def FranklConjecture : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
    (∃ A∈F, A.Nonempty) →
    (∀ A∈F, ∀ B∈F, A∪B∈F) →
    ∃ x : α, (∃ A∈F, x∈A) ∧ F.card ≤ 2*countContaining F x

open Bipartite

/-- The restricted graph question on the actual two-shore presentation.
SimpleGraph contains only crossing edges by graph_bipartite_with. -/
def RestrictedGraphFrankl (t : ℕ) : Prop :=
  ∀ (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R : ι → α → Prop), Nonempty ι → Nonempty α → Common t R →
    (graph R).Connected → (graph R).diam≤3 →
    (∃ d, 0<d ∧ (graph R).IsRegularOfDegree d) →
    ShoreTransitive R →
    (∃ e : ι, 2*countContaining (maxStableFamily R) (Sum.inl e) ≤ (maxStableFamily R).card) ∧
    (∃ x : α, 2*countContaining (maxStableFamily R) (Sum.inr x) ≤ (maxStableFamily R).card)

private theorem frankl_on_right_shore (H : FranklConjecture) {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] (R : ι → α → Prop)
    (hnon : ∃ e x, R e x) :
    ∃ x : α, 2*countContaining (maxStableFamily R) (Sum.inr x) ≤ (maxStableFamily R).card := by
  obtain ⟨e,x,he⟩ := hnon
  let ed := edgesOf R
  have hEdge : ed e ∈ UnionClosure ed := mem_unionClosure.mpr ⟨{e},by simp [unionOf]⟩
  obtain ⟨y,hy,hf⟩ := H α (UnionClosure ed)
    ⟨ed e,hEdge,⟨x,mem_leftNeighbors.mpr he⟩⟩
    (fun A hA B hB => unionClosure_union_closed ed hA hB)
  refine ⟨y,?_⟩
  have hC := unionStable_count ed
  have hF := unionStable_frequency_complement ed y
  rw [show incidence ed=R from incidence_edgesOf R] at hC hF
  omega

theorem frankl_implies_restricted_graph (t : ℕ) (ht : 0<t) (H : FranklConjecture) :
    RestrictedGraphFrankl t := by
  intro ι α _ _ _ _ R hι hα hC hcon hdiam hreg htrans
  have hnon : ∃ e x, R e x := by
    obtain ⟨e⟩ := hι
    obtain ⟨x,hx⟩ := hC.1 {e} (by simp) (by simp; omega)
    exact ⟨e,x,hx e (by simp)⟩
  refine ⟨?_,frankl_on_right_shore H R hnon⟩
  obtain ⟨e,h⟩ := frankl_on_right_shore H (flip R) (by
    obtain ⟨e,x,hx⟩ := hnon
    exact ⟨x,e,hx⟩)
  refine ⟨e,?_⟩
  have hc := swapSet_count R (Sum.inl e)
  change _ = countContaining (maxStableFamily (flip R)) (Sum.inr e) at hc
  have hcN := swapSet_family_card R
  omega

theorem twins_counterexample_graph {ι α : Type}
    [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] [Nonempty ι] [Nonempty α]
    (edge : ι → Finset α) {a b t : ℕ} (ha : 0<a) (hb : 0<b) (ht : 2≤t)
    (hA : ∀ e, (leftNeighbors (incidence edge) e).card=a)
    (hB : ∀ x, (rightNeighbors (incidence edge) x).card=b)
    (hC : Common t (incidence edge)) (hT : ShoreTransitive (incidence edge))
    (hFreq : ∀ x, 2*countContaining (UnionClosure edge) x < (UnionClosure edge).card) :
    ¬ RestrictedGraphFrankl t := by
  intro H
  let R := incidence edge
  let Rt := twin R a b
  letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hCt : Common t Rt := common_twins ha hb hC
  have ⟨hc,hd⟩ := graph_connected_diam ht hCt
  obtain ⟨_,v,hv⟩ := H (ι×Fin a) (α×Fin b) Rt inferInstance inferInstance hCt hc hd
    ⟨a*b,Nat.mul_pos ha hb,twin_graph_regular R a b hA hB⟩ (shoreTransitive_twins hT a b)
  have htC := twin_stable_count R ha hb
  have htF := twin_stable_frequency R ha hb (Sum.inr v)
  change countContaining (maxStableFamily Rt) (.inr v) =
    countContaining (maxStableFamily R) (.inr v.1) at htF
  have hCount := unionStable_count edge
  have hComp := unionStable_frequency_complement edge v.1
  have hLow := hFreq v.1
  change 2 * countContaining (maxStableFamily Rt) (.inr v) ≤ (maxStableFamily Rt).card at hv
  change _ = (maxStableFamily R).card at hCount
  change _ + countContaining (maxStableFamily R) (.inr v.1) = _ at hComp
  change (maxStableFamily Rt).card = (maxStableFamily R).card at htC
  omega

#print axioms graph_bipartite
#print axioms frankl_implies_restricted_graph
#print axioms twins_counterexample_graph
end OSP.Frankl
