import FranklIncidence
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

open Finset Function
namespace OSP.Frankl
namespace Bipartite

variable {ι α : Type*}

def twin (R : ι → α → Prop) (a b : ℕ) : (ι×Fin a) → (α×Fin b) → Prop :=
  fun x y => R x.1 y.1

def proj (a b : ℕ) : ((ι×Fin a)⊕(α×Fin b)) → ι⊕α :=
  Sum.map Prod.fst Prod.fst

theorem twin_adj (R : ι → α → Prop) (a b : ℕ) (x y : (ι×Fin a)⊕(α×Fin b)) :
    adj (twin R a b) x y ↔ adj R (proj a b x) (proj a b y) := by
  cases x <;> cases y <;> rfl

def representative (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ι⊕α → ((ι×Fin a)⊕(α×Fin b)) :=
  Sum.map (fun e => (e,⟨0,ha⟩)) (fun x => (x,⟨0,hb⟩))

@[simp] theorem proj_representative (a b : ℕ) (ha : 0<a) (hb : 0<b) (x : ι⊕α) :
    proj a b (representative a b ha hb x) = x := by cases x <;> rfl

section Finite
variable [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

def expand (a b : ℕ) (M : Finset (ι⊕α)) : Finset ((ι×Fin a)⊕(α×Fin b)) :=
  univ.filter fun v => proj a b v ∈ M

def contract (a b : ℕ) (M : Finset ((ι×Fin a)⊕(α×Fin b))) : Finset (ι⊕α) :=
  M.image (proj a b)

@[simp] theorem mem_expand (a b : ℕ) (M : Finset (ι⊕α)) (x : (ι×Fin a)⊕(α×Fin b)) :
    x ∈ expand a b M ↔ proj a b x ∈ M := by simp [expand]

theorem max_expand (R : ι → α → Prop) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {M : Finset (ι⊕α)} (h : MaxStable R M) : MaxStable (twin R a b) (expand a b M) := by
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    exact h.1 _ ((mem_expand ..).mp hx) _ ((mem_expand ..).mp hy) ((twin_adj ..).mp he)
  · intro x hx
    obtain ⟨z,hz,hzAdj⟩ := h.2 (proj a b x) (fun hh => hx ((mem_expand ..).mpr hh))
    refine ⟨representative a b ha hb z,(mem_expand ..).mpr (by simpa),?_⟩
    exact (twin_adj ..).mpr (by simpa)

theorem max_contract (R : ι → α → Prop) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {M : Finset ((ι×Fin a)⊕(α×Fin b))} (h : MaxStable (twin R a b) M) :
    MaxStable R (contract a b M) := by
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact h.1 _ hu _ hv ((twin_adj ..).mpr he)
  · intro x hx
    have hnot : representative a b ha hb x∉M := by
      intro hh
      exact hx (mem_image.mpr ⟨_,hh,proj_representative ..⟩)
    obtain ⟨z,hz,hadj⟩ := h.2 _ hnot
    exact ⟨proj a b z,mem_image.mpr ⟨z,hz,rfl⟩, by
      simpa only [proj_representative] using (twin_adj ..).mp hadj⟩

theorem contract_expand {a b : ℕ} (ha : 0<a) (hb : 0<b) (M : Finset (ι⊕α)) :
    contract a b (expand a b M) = M := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_expand ..).mp hy
  · intro h
    exact mem_image.mpr ⟨representative a b ha hb x,(mem_expand ..).mpr (by simpa),proj_representative ..⟩

theorem expand_contract (R : ι → α → Prop) {a b : ℕ}
    {M : Finset ((ι×Fin a)⊕(α×Fin b))} (h : MaxStable (twin R a b) M) :
    expand a b (contract a b M) = M := by
  classical
  ext v
  rw [mem_expand]
  constructor
  · intro hv
    obtain ⟨w,hw,he⟩ := mem_image.mp hv
    by_contra hnot
    obtain ⟨u,hu,ha⟩ := h.2 v hnot
    exact h.1 w hw u hu ((twin_adj ..).mpr (he.symm ▸ (twin_adj ..).mp ha))
  · intro hv
    exact mem_image.mpr ⟨v,hv,rfl⟩

def twinStableEquiv (R : ι → α → Prop) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    ↥(maxStableFamily R) ≃ ↥(maxStableFamily (twin R a b)) where
  toFun M := by
    have hm := (mem_maxStableFamily R M.val).mp M.property
    exact ⟨expand a b M.val,(mem_maxStableFamily (twin R a b) _).mpr (max_expand R ha hb hm)⟩
  invFun M := by
    have hm := (mem_maxStableFamily (twin R a b) M.val).mp M.property
    exact ⟨contract a b M.val,(mem_maxStableFamily R _).mpr (max_contract R ha hb hm)⟩
  left_inv M := by
    apply Subtype.ext
    change contract a b (expand a b M.val) = M.val
    exact contract_expand ha hb M.val
  right_inv M := by
    apply Subtype.ext
    change expand a b (contract a b M.val) = M.val
    exact expand_contract R ((mem_maxStableFamily (twin R a b) M.val).mp M.property)

theorem twin_stable_count (R : ι → α → Prop) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (maxStableFamily (twin R a b)).card = (maxStableFamily R).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (twinStableEquiv R ha hb).symm

theorem twin_stable_frequency (R : ι → α → Prop) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (x : (ι×Fin a)⊕(α×Fin b)) :
    countContaining (maxStableFamily (twin R a b)) x =
      countContaining (maxStableFamily R) (proj a b x) := by
  classical
  symm
  apply card_bij (fun M _ => expand a b M)
  · intro M h
    exact mem_filter.mpr ⟨(mem_maxStableFamily ..).mpr
      (max_expand R ha hb ((mem_maxStableFamily ..).mp (mem_filter.mp h).1)),
      (mem_expand ..).mpr (mem_filter.mp h).2⟩
  · intro M _ N _ h
    exact (contract_expand ha hb M).symm.trans ((congrArg (contract a b) h).trans (contract_expand ha hb N))
  · intro N hN
    have hMax := (mem_maxStableFamily ..).mp (mem_filter.mp hN).1
    exact ⟨contract a b N, mem_filter.mpr
      ⟨(mem_maxStableFamily ..).mpr (max_contract R ha hb hMax),
      mem_image.mpr ⟨x,(mem_filter.mp hN).2,rfl⟩⟩,expand_contract R hMax⟩

noncomputable def leftNeighbors (R : ι → α → Prop) (e : ι) : Finset α := by
  classical
  exact univ.filter (R e)

noncomputable def rightNeighbors (R : ι → α → Prop) (x : α) : Finset ι := by
  classical
  exact univ.filter (fun e => R e x)

@[simp] theorem mem_leftNeighbors {R : ι → α → Prop} {e : ι} {x : α} :
    x∈leftNeighbors R e ↔ R e x := by classical simp [leftNeighbors]

@[simp] theorem mem_rightNeighbors {R : ι → α → Prop} {e : ι} {x : α} :
    e∈rightNeighbors R x ↔ R e x := by classical simp [rightNeighbors]

theorem twin_left_degree (R : ι → α → Prop) (a b : ℕ) (e : ι × Fin a) :
    (leftNeighbors (twin R a b) e).card = (leftNeighbors R e.1).card*b := by
  classical
  have he : leftNeighbors (twin R a b) e = (leftNeighbors R e.1) ×ˢ (univ : Finset (Fin b)) := by
    ext x
    simp [twin]
  rw [he,card_product,card_univ,Fintype.card_fin]

theorem twin_right_degree (R : ι → α → Prop) (a b : ℕ) (x : α × Fin b) :
    (rightNeighbors (twin R a b) x).card = (rightNeighbors R x.1).card*a := by
  classical
  have he : rightNeighbors (twin R a b) x = (rightNeighbors R x.1) ×ˢ (univ : Finset (Fin a)) := by
    ext e
    simp [twin]
  rw [he,card_product,card_univ,Fintype.card_fin]

def Common (t : ℕ) (R : ι → α → Prop) : Prop :=
  (∀ E : Finset ι, E.Nonempty → E.card≤t → ∃ x, ∀ e∈E, R e x) ∧
  (∀ X : Finset α, X.Nonempty → X.card≤t → ∃ e, ∀ x∈X, R e x)

theorem common_twins {t a b : ℕ} {R : ι → α → Prop} (ha : 0<a) (hb : 0<b) (h : Common t R) :
    Common t (twin R a b) := by
  constructor
  · intro E hE hc
    obtain ⟨x,hx⟩ := h.1 (E.image Prod.fst) (hE.image _) (card_image_le.trans hc)
    exact ⟨(x,⟨0,hb⟩),fun e he => hx e.1 (mem_image_of_mem _ he)⟩
  · intro X hX hc
    obtain ⟨e,he⟩ := h.2 (X.image Prod.fst) (hX.image _) (card_image_le.trans hc)
    exact ⟨(e,⟨0,ha⟩),fun x hx => he x.1 (mem_image_of_mem _ hx)⟩

end Finite

def ShoreTransitive (R : ι → α → Prop) : Prop :=
  ∀ e f, ∃ σ : ι ≃ ι, ∃ τ : α ≃ α, σ e = f ∧ (∀ x y, R (σ x) (τ y) ↔ R x y)

theorem shoreTransitive_twins {R : ι → α → Prop} (h : ShoreTransitive R) (a b : ℕ) :
    ShoreTransitive (twin R a b) := by
  intro e f
  obtain ⟨σ,τ,he,hAdj⟩ := h e.1 f.1
  refine ⟨σ.prodCongr (Equiv.swap e.2 f.2),τ.prodCongr (Equiv.refl _),?_,?_⟩
  · ext <;> simp [he]
  · exact fun x y => hAdj x.1 y.1

#print axioms twinStableEquiv
#print axioms twin_stable_frequency
#print axioms common_twins
#print axioms shoreTransitive_twins
end Bipartite
end OSP.Frankl
