import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset Function
open scoped BigOperators
namespace OSP.Frankl

def histogram {I β : Type*} [Fintype I] [DecidableEq β] (w : I → β) (b : β) : ℕ :=
  (univ.filter (fun i => w i=b)).card

def ExactType {I β : Type*} [Fintype I] [DecidableEq β] (m : β → ℕ) (w : I → β) : Prop :=
  ∀ b, histogram w b = m b

theorem histogram_eq_fiber {I β : Type*} [Fintype I] [DecidableEq β] (w : I → β) (b : β) :
    histogram w b = Fintype.card {i // w i=b} :=
  (Fintype.card_subtype (fun i => w i=b)).symm

theorem histogram_sum {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (w : I → β) : (∑ b, histogram w b) = Fintype.card I := by
  simpa [histogram] using (card_eq_sum_card_fiberwise (f:=w) (s:=univ) (t:=univ)
    (fun _ _ => mem_univ _)).symm

theorem histogram_perm {I β : Type*} [Fintype I] [DecidableEq β]
    (w : I → β) (σ : Equiv.Perm I) (b : β) :
    histogram (w ∘ σ) b = histogram w b := by
  rw [histogram_eq_fiber,histogram_eq_fiber]
  exact Fintype.card_congr
    { toFun := fun i => ⟨σ i,i.property⟩
      invFun := fun i => ⟨σ.symm i,by change w (σ (σ.symm i.val))=b; rw [σ.apply_symm_apply]; exact i.property⟩
      left_inv := fun i => Subtype.ext (σ.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (σ.apply_symm_apply i.val) }

theorem exactType_nonempty {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (m : β→ℕ) (hm : (∑ b, m b)=Fintype.card I) :
    ∃ w : I → β, ExactType m w := by
  classical
  have hc : Fintype.card I = Fintype.card (Σ b, Fin (m b)) := by simpa using hm.symm
  let e := Fintype.equivOfCardEq hc
  let w : I → β := fun i => (e i).1
  refine ⟨w,fun b => ?_⟩
  rw [histogram_eq_fiber]
  let g : {i // w i=b} ≃ Fin (m b) :=
    { toFun := fun i => Fin.cast (congrArg m i.property) (e i.val).2
      invFun := fun j => ⟨e.symm ⟨b,j⟩,by change (e (e.symm _)).1=_; simp⟩
      left_inv := by
        intro i
        apply Subtype.ext
        change e.symm ⟨b, Fin.cast (congrArg m i.property) (e i.val).2⟩ = i.val
        apply e.injective
        rw [e.apply_symm_apply]
        have castback (z : Σ b, Fin (m b)) (h : z.1=b) :
            (⟨b,Fin.cast (congrArg m h) z.2⟩ : Σ b, Fin (m b))=z := by
          obtain ⟨u,hu⟩ := z
          cases h
          rfl
        exact castback (e i.val) i.property
      right_inv := by
        intro j
        apply Fin.ext
        change ((e (e.symm ⟨b,j⟩)).2).val = j.val
        exact congrArg (fun z : Σ b, Fin (m b) => z.2.val) (e.apply_symm_apply ⟨b,j⟩) }
  simpa using Fintype.card_congr g

theorem perm_of_same_type {I β : Type*} [Fintype I] [DecidableEq β]
    {m : β→ℕ} {v w : I→β} (hv : ExactType m v) (hw : ExactType m w) :
    ∃ σ : Equiv.Perm I, ∀ i, w (σ i)=v i := by
  classical
  let e (b : β) : {i // v i=b} ≃ {i // w i=b} :=
    Fintype.equivOfCardEq (by rw [← histogram_eq_fiber,← histogram_eq_fiber,hv b,hw b])
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem exactType_pin {I β : Type*} [Fintype I] [Fintype β] [DecidableEq I] [DecidableEq β]
    {m : β→ℕ} (hm : (∑ b, m b)=Fintype.card I) (top : β)
    (S : Finset I) (hS : S.card≤m top) :
    ∃ w : I → β, ExactType m w ∧ ∀ i∈S, w i=top := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨w,hw⟩ := exactType_nonempty m hm
    exact ⟨w,hw,by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hS
    obtain ⟨w,hw,hpin⟩ := ih (by omega)
    by_cases hw' : w i=top
    · refine ⟨w,hw,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact hw'
      · exact hpin j hj
    · have hex : ∃ j, w j=top ∧ j∉S := by
        by_contra! hn
        have hSub : (univ.filter fun j => w j=top) ⊆ S :=
          fun j hj => hn j ((mem_filter.mp hj).2)
        have hc := card_le_card hSub
        change histogram w top ≤ S.card at hc
        rw [hw top] at hc
        omega
      obtain ⟨j,hj,hjS⟩ := hex
      let σ := Equiv.swap i j
      refine ⟨w ∘ σ,fun b => (histogram_perm w σ b).trans (hw b),fun a ha => ?_⟩
      rcases mem_insert.mp ha with hea|ha
      · subst a
        simpa [σ] using hj
      · have hne1 : a ≠ i := fun hh => hi (hh ▸ ha)
        have hne2 : a ≠ j := fun hh => hjS (hh ▸ ha)
        simp only [comp_apply,σ,Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hpin a ha

#print axioms exactType_nonempty
#print axioms perm_of_same_type
#print axioms exactType_pin
end OSP.Frankl
