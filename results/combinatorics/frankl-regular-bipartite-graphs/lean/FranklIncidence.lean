import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

open Finset Function
namespace OSP.Frankl

namespace Bipartite
variable {ι α : Type*}

def adj (R : ι → α → Prop) : ι ⊕ α → ι ⊕ α → Prop
  | .inl e,.inr x => R e x
  | .inr x,.inl e => R e x
  | _,_ => False

theorem adj_symm (R : ι → α → Prop) : Symmetric (adj R) := by
  rintro (x|x) (y|y) h <;> exact h

theorem adj_irrefl (R : ι → α → Prop) (v : ι⊕α) : ¬ adj R v v := by
  cases v <;> simp [adj]

def Stable [DecidableEq ι] [DecidableEq α] (R : ι → α → Prop) (M : Finset (ι⊕α)) : Prop :=
  ∀ v ∈ M, ∀ w ∈ M, ¬ adj R v w

def MaxStable [DecidableEq ι] [DecidableEq α] (R : ι → α → Prop) (M : Finset (ι⊕α)) : Prop :=
  Stable R M ∧ ∀ v, v∉M → ∃ w∈M, adj R v w

theorem maxStable_iff_maximal [DecidableEq ι] [DecidableEq α] (R : ι → α → Prop) (M : Finset (ι⊕α)) :
    MaxStable R M ↔ Stable R M ∧ ∀ N, M ⊆ N → Stable R N → N=M := by
  classical
  constructor
  · rintro ⟨hs,hd⟩
    refine ⟨hs,fun N hMN hN => Subset.antisymm ?_ hMN⟩
    intro v hv
    by_contra hvM
    obtain ⟨w,hw,hadj⟩ := hd v hvM
    exact hN v hv w (hMN hw) hadj
  · rintro ⟨hM,hmax⟩
    refine ⟨hM,fun v hv => ?_⟩
    by_contra! hn
    have hnew : Stable R (insert v M) := by
      intro x hx y hy
      rcases mem_insert.mp hx with he|hx
      · subst x
        rcases mem_insert.mp hy with he|hy
        · subst y
          exact adj_irrefl _ _
        · exact hn y hy
      · rcases mem_insert.mp hy with he|hy
        · subst y
          exact fun h => hn x hx (adj_symm R h)
        · exact hM x hx y hy
    exact hv (hmax _ (subset_insert ..) hnew ▸ mem_insert_self ..)

noncomputable def maxStableFamily [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R : ι → α → Prop) : Finset (Finset (ι⊕α)) := by
  classical
  exact univ.powerset.filter (MaxStable R)

@[simp] theorem mem_maxStableFamily [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (R : ι → α → Prop) (M : Finset (ι⊕α)) :
    M ∈ maxStableFamily R ↔ MaxStable R M := by
  classical
  simp [maxStableFamily]

end Bipartite

section Union
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

def unionOf (edge : ι → Finset α) (E : Finset ι) : Finset α := E.biUnion edge

def UnionClosure (edge : ι → Finset α) : Finset (Finset α) :=
  univ.powerset.image (unionOf edge)

@[simp] theorem mem_unionOf {edge : ι → Finset α} {E : Finset ι} {x : α} :
    x ∈ unionOf edge E ↔ ∃ e ∈ E, x ∈ edge e := mem_biUnion

@[simp] theorem mem_unionClosure {edge : ι → Finset α} {B : Finset α} :
    B ∈ UnionClosure edge ↔ ∃ E, unionOf edge E = B := by
  simp [UnionClosure,mem_image]

theorem empty_mem_unionClosure (edge : ι → Finset α) : ∅ ∈ UnionClosure edge :=
  mem_unionClosure.mpr ⟨∅,rfl⟩

theorem unionClosure_union_closed (edge : ι → Finset α) {A B : Finset α}
    (hA : A ∈ UnionClosure edge) (hB : B ∈ UnionClosure edge) : A∪B ∈ UnionClosure edge := by
  obtain ⟨I,rfl⟩ := mem_unionClosure.mp hA
  obtain ⟨J,rfl⟩ := mem_unionClosure.mp hB
  refine mem_unionClosure.mpr ⟨I∪J,?_⟩
  ext x
  simp only [mem_unionOf,mem_union]
  constructor
  · rintro ⟨e,he,hx⟩
    exact he.elim (fun he => Or.inl ⟨e,he,hx⟩) (fun he => Or.inr ⟨e,he,hx⟩)
  · rintro (⟨e,he,hx⟩|⟨e,he,hx⟩)
    · exact ⟨e,Or.inl he,hx⟩
    · exact ⟨e,Or.inr he,hx⟩

def incidence (edge : ι → Finset α) (e : ι) (x : α) : Prop := x ∈ edge e

def stableOf (edge : ι → Finset α) (B : Finset α) : Finset (ι⊕α) :=
  ((univ.filter fun e => edge e ⊆ B).map Function.Embedding.inl) ∪
    ((univ \ B).map Function.Embedding.inr)

@[simp] theorem inl_mem_stableOf (edge : ι → Finset α) (B : Finset α) (e : ι) :
    Sum.inl e ∈ stableOf edge B ↔ edge e ⊆ B := by
  simp [stableOf]

@[simp] theorem inr_mem_stableOf (edge : ι → Finset α) (B : Finset α) (x : α) :
    Sum.inr x ∈ stableOf edge B ↔ x∉B := by
  simp [stableOf]

def edgesIn (M : Finset (ι⊕α)) : Finset ι := univ.filter (fun e => Sum.inl e∈M)
def missingPoints (M : Finset (ι⊕α)) : Finset α := univ.filter (fun x => Sum.inr x∉M)

@[simp] theorem mem_edgesIn (M : Finset (ι⊕α)) (e : ι) : e∈edgesIn M ↔ Sum.inl e∈M := by simp [edgesIn]
@[simp] theorem mem_missingPoints (M : Finset (ι⊕α)) (x : α) :
    x∈missingPoints M ↔ Sum.inr x∉M := by simp [missingPoints]

theorem stableOf_maxStable (edge : ι → Finset α) {B : Finset α} (hB : B∈UnionClosure edge) :
    Bipartite.MaxStable (incidence edge) (stableOf edge B) := by
  classical
  refine ⟨?_,?_⟩
  · rintro (e|x) he (f|y) hf <;> simp_all [Bipartite.adj,incidence]
    · exact fun hm => hf (he hm)
    · exact fun hm => he (hf hm)
  · rintro (e|x) h
    · have hh : ¬ edge e ⊆ B := by simpa using h
      obtain ⟨x,hx,hxB⟩ := by simpa [Finset.subset_iff] using hh
      exact ⟨Sum.inr x,(inr_mem_stableOf ..).mpr hxB,hx⟩
    · have hx : x∈B := by simpa using h
      obtain ⟨E,rfl⟩ := mem_unionClosure.mp hB
      obtain ⟨e,he,hex⟩ := mem_unionOf.mp hx
      exact ⟨Sum.inl e,(inl_mem_stableOf ..).mpr (fun _ hy => mem_unionOf.mpr ⟨e,he,hy⟩),hex⟩

theorem missingPoints_eq_union (edge : ι → Finset α) {M : Finset (ι⊕α)}
    (hM : Bipartite.MaxStable (incidence edge) M) :
    missingPoints M = unionOf edge (edgesIn M) := by
  ext x
  rw [mem_missingPoints,mem_unionOf]
  constructor
  · intro hx
    obtain ⟨v,hv,hadj⟩ := hM.2 (.inr x) hx
    cases v with
    | inl e => exact ⟨e,(mem_edgesIn ..).mpr hv,hadj⟩
    | inr y => exact hadj.elim
  · rintro ⟨e,he,hx⟩ hIn
    exact hM.1 _ ((mem_edgesIn ..).mp he) _ hIn hx

theorem stableOf_missingPoints (edge : ι → Finset α) {M : Finset (ι⊕α)}
    (hM : Bipartite.MaxStable (incidence edge) M) : stableOf edge (missingPoints M) = M := by
  classical
  ext v
  cases v with
  | inr x => simp
  | inl e =>
    rw [inl_mem_stableOf]
    constructor
    · intro he
      by_contra hn
      obtain ⟨w,hw,hadj⟩ := hM.2 (.inl e) hn
      cases w with
      | inl f => exact hadj.elim
      | inr x => exact (mem_missingPoints ..).mp (he (show x∈edge e from hadj)) hw
    · intro he x hx
      exact (mem_missingPoints ..).mpr (fun hx' => hM.1 _ he _ hx' hx)

theorem missingPoints_stableOf (edge : ι → Finset α) (B : Finset α) :
    missingPoints (stableOf edge B) = B := by
  classical
  ext x
  simp

set_option maxHeartbeats 600000 in
def unionStableEquiv (edge : ι → Finset α) :
    ↥(UnionClosure edge) ≃ ↥(Bipartite.maxStableFamily (incidence edge)) where
  toFun B := by
    refine ⟨stableOf edge B.val,?_⟩
    exact (Bipartite.mem_maxStableFamily (incidence edge) _).mpr (stableOf_maxStable edge B.property)
  invFun M := by
    refine ⟨missingPoints M.val,?_⟩
    apply (mem_unionClosure (edge:=edge)).mpr
    have hm := (Bipartite.mem_maxStableFamily (incidence edge) M.val).mp M.property
    exact ⟨edgesIn M.val,(missingPoints_eq_union edge hm).symm⟩
  left_inv B := by
    apply Subtype.ext
    change missingPoints (stableOf edge B.val) = B.val
    exact missingPoints_stableOf edge B.val
  right_inv M := by
    apply Subtype.ext
    change stableOf edge (missingPoints M.val) = M.val
    exact stableOf_missingPoints edge ((Bipartite.mem_maxStableFamily (incidence edge) M.val).mp M.property)

def countContaining {γ : Type*} [DecidableEq γ] (F : Finset (Finset γ)) (x : γ) : ℕ :=
  (F.filter fun E => x∈E).card

theorem unionStable_count (edge : ι → Finset α) :
    (UnionClosure edge).card = (Bipartite.maxStableFamily (incidence edge)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (unionStableEquiv edge)

theorem unionStable_frequency_complement (edge : ι → Finset α) (x : α) :
    countContaining (UnionClosure edge) x +
      countContaining (Bipartite.maxStableFamily (incidence edge)) (Sum.inr x) =
      (UnionClosure edge).card := by
  classical
  let F := UnionClosure edge
  let G := Bipartite.maxStableFamily (incidence edge)
  have hC : (F.filter (fun E => x∉E)).card =
      (G.filter (fun M => Sum.inr x ∈ M)).card := by
    apply card_bij (fun E he => stableOf edge E)
    · intro E he
      exact mem_filter.mpr ⟨(Bipartite.mem_maxStableFamily ..).mpr
        (stableOf_maxStable edge (mem_filter.mp he).1),(inr_mem_stableOf ..).mpr (mem_filter.mp he).2⟩
    · intro A hA B hB e
      exact (missingPoints_stableOf edge A).symm.trans
        ((congrArg missingPoints e).trans (missingPoints_stableOf edge B))
    · intro M hM
      have hh := (Bipartite.mem_maxStableFamily ..).mp (mem_filter.mp hM).1
      refine ⟨missingPoints M, mem_filter.mpr ⟨mem_unionClosure.mpr
        ⟨edgesIn M,(missingPoints_eq_union edge hh).symm⟩,?_⟩,stableOf_missingPoints edge hh⟩
      exact fun he => (mem_missingPoints ..).mp he (mem_filter.mp hM).2
  change (F.filter (fun E => x∈E)).card + (G.filter (fun M => Sum.inr x ∈ M)).card = F.card
  rw [← hC]
  exact card_filter_add_card_filter_not (fun E => x∈E)

#print axioms unionStableEquiv
#print axioms unionStable_frequency_complement
end Union
end OSP.Frankl
