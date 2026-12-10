import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace OSP.MarcusMoments
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def Fiber (s t : Finset α) :=
  {e : Equiv.Perm α // ∀ x : α, x∈s ↔ e x∈t}

def joinParts (s t : Finset α)
    (u : {x // x∈s} ≃ {x // x∈t}) (v : {x // x∉s} ≃ {x // x∉t}) : Equiv.Perm α :=
  (Equiv.sumCompl (· ∈ s)).symm.trans ((u.sumCongr v).trans (Equiv.sumCompl (· ∈ t)))

theorem joinParts_pos (s t : Finset α) (u : {x // x∈s} ≃ {x // x∈t})
    (v : {x // x∉s} ≃ {x // x∉t}) (x : α) (hx : x∈s) :
    joinParts s t u v x = (u ⟨x,hx⟩ : α) := by
  simp [joinParts, Equiv.sumCompl_symm_apply_of_pos hx]

theorem joinParts_neg (s t : Finset α) (u : {x // x∈s} ≃ {x // x∈t})
    (v : {x // x∉s} ≃ {x // x∉t}) (x : α) (hx : x∉s) :
    joinParts s t u v x = (v ⟨x,hx⟩ : α) := by
  simp [joinParts, Equiv.sumCompl_symm_apply_of_neg hx]

def fiberEquiv (s t : Finset α) : Fiber s t ≃
    (({x // x∈s} ≃ {x // x∈t}) × ({x // x∉s} ≃ {x // x∉t})) where
  toFun e := ⟨e.1.subtypeEquiv e.2, e.1.subtypeEquiv (fun x => not_congr (e.2 x))⟩
  invFun e := ⟨joinParts s t e.1 e.2, fun x => by
    by_cases h : x∈s
    · rw [joinParts_pos s t e.1 e.2 x h]
      exact iff_of_true h (e.1 ⟨x,h⟩).2
    · rw [joinParts_neg s t e.1 e.2 x h]
      exact iff_of_false h (e.2 ⟨x,h⟩).2⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    by_cases h : x∈s
    · exact joinParts_pos s t _ _ x h
    · exact joinParts_neg s t _ _ x h
  right_inv e := by
    apply Prod.ext
    · ext x
      exact joinParts_pos s t e.1 e.2 x.1 x.2
    · ext x
      exact joinParts_neg s t e.1 e.2 x.1 x.2

instance fiberFintype (s t : Finset α) : Fintype (Fiber s t) := by
  classical
  unfold Fiber
  infer_instance

theorem fiber_card_equal (s t : Finset α) (h : s.card=t.card) :
    Fintype.card (Fiber s t) = s.card.factorial * (Fintype.card α-s.card).factorial := by
  classical
  have E : {x // x∈s} ≃ {x // x∈t} := Finset.equivOfCardEq h
  have f : (sᶜ : Finset α).card = (tᶜ : Finset α).card := by simp [Finset.card_compl,h]
  have Ec : {x // x∉s} ≃ {x // x∉t} :=
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)).trans
      ((Finset.equivOfCardEq f).trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))
  rw [Fintype.card_congr (fiberEquiv s t), Fintype.card_prod,
      Fintype.card_equiv E, Fintype.card_equiv Ec]
  congr 2
  · exact Fintype.card_coe s
  · have H := Fintype.card_congr (Equiv.subtypeEquivRight (fun x : α =>
        (Finset.mem_compl (s:=s) (a:=x)).symm))
    exact H.trans ((Fintype.card_coe sᶜ).trans (Finset.card_compl s))

theorem fiber_card_ne (s t : Finset α) (h : s.card≠t.card) :
    Fintype.card (Fiber s t) = 0 := by
  classical
  haveI : IsEmpty (Fiber s t) := ⟨fun e => h (by
    simpa only [Fintype.card_coe] using Fintype.card_congr (e.1.subtypeEquiv e.2))⟩
  exact Fintype.card_eq_zero

variable {R : Type*} [CommSemiring R]

def switchedProd (a b : α → R) (s : Finset α) : R :=
  (∏ i ∈ s, a i)*(∏ i ∈ sᶜ, b i)

theorem product_expand (a b c d : α → R) (e : Equiv.Perm α) :
    (∏ i, (a i*c (e i)+b i*d (e i))) =
      ∑ s : Finset α, switchedProd a b s * switchedProd (c∘e) (d∘e) s := by
  classical
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  simp only [switchedProd, Function.comp_apply, Finset.prod_mul_distrib]
  ac_rfl

theorem map_iff (s t : Finset α) (e : Equiv.Perm α) :
    s.map e.toEmbedding = t ↔ ∀ x : α, x∈s ↔ e x∈t := by
  constructor
  · intro h x
    rw [← h]
    simp
  · intro h
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← h]
    simp

theorem fiber_filter_card (s t : Finset α) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter fun e => s.map e.toEmbedding=t).card
      = if s.card=t.card then s.card.factorial*(Fintype.card α-s.card).factorial else 0 := by
  classical
  let E : ((Finset.univ : Finset (Equiv.Perm α)).filter fun e => s.map e.toEmbedding=t) ≃ Fiber s t :=
    Equiv.subtypeEquivRight fun e => by simp [map_iff]
  rw [← Fintype.card_coe, Fintype.card_congr E]
  split_ifs with h
  · exact fiber_card_equal s t h
  · exact fiber_card_ne s t h

theorem switchedProd_map (c d : α → R) (s : Finset α) (e : Equiv.Perm α) :
    switchedProd (c∘e) (d∘e) s = switchedProd c d (s.map e.toEmbedding) := by
  have hh : (sᶜ : Finset α).map e.toEmbedding = (s.map e.toEmbedding)ᶜ := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp
  unfold switchedProd
  rw [← hh]
  simp [Finset.prod_map,Function.comp_def]

theorem permanent_rank_two_expansion (a b c d : α → R) :
    (∑ e : Equiv.Perm α, ∏ i, (a i*c (e i)+b i*d (e i))) =
      ∑ s : Finset α, ∑ t : Finset α,
        (if s.card=t.card then s.card.factorial*(Fintype.card α-s.card).factorial else 0 : ℕ) •
          (switchedProd a b s * switchedProd c d t) := by
  classical
  calc
    _ = ∑ e : Equiv.Perm α, ∑ s : Finset α,
        switchedProd a b s * switchedProd c d (s.map e.toEmbedding) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [product_expand]
      apply Finset.sum_congr rfl
      intro s _
      rw [switchedProd_map]
    _ = ∑ s : Finset α, ∑ e : Equiv.Perm α,
        switchedProd a b s * switchedProd c d (s.map e.toEmbedding) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_fiberwise Finset.univ (fun e : Equiv.Perm α => s.map e.toEmbedding)
         (fun e => switchedProd a b s * switchedProd c d (s.map e.toEmbedding))]
      apply Finset.sum_congr rfl
      intro t ht
      calc
        _ = ∑ e ∈ (Finset.univ : Finset (Equiv.Perm α)).filter
            (fun e => s.map e.toEmbedding=t), switchedProd a b s * switchedProd c d t := by
          apply Finset.sum_congr rfl
          intro e he
          rw [(Finset.mem_filter.mp he).2]
        _ = _ := by rw [Finset.sum_const, fiber_filter_card]

#print axioms permanent_rank_two_expansion
#print axioms fiber_filter_card
#print axioms switchedProd_map
#print axioms fiber_card_equal
#print axioms fiber_card_ne
#print axioms product_expand

end
end OSP.MarcusMoments
