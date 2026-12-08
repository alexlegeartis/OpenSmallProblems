import FranklMultinomial
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Function
open scoped BigOperators
namespace OSP.Frankl
noncomputable section

theorem exactType_event_histogram {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    {m : β→ℕ} {w : I→β} (h : ExactType m w) (P : β→Prop) [DecidablePred P] :
    (univ.filter (fun i => P (w i))).card = ∑ b ∈ univ.filter P, m b := by
  have hh := card_eq_sum_card_fiberwise (f:=w) (s:=univ.filter (fun i => P (w i)))
    (t:=univ.filter P) (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
  apply hh.trans (sum_congr rfl ?_)
  intro b hb
  have hb' := (mem_filter.mp hb).2
  have he :
      ((univ.filter (fun i => P (w i))).filter fun i => w i=b) =
        univ.filter (fun i => w i=b) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun he=>⟨by simpa only [he] using hb',he⟩⟩
  rw [he]
  exact h b

theorem typeEvent_position_const {I β : Type*} [Fintype I] [Fintype β] [DecidableEq I] [DecidableEq β]
    (m : β→ℕ) (P : β→Prop) [DecidablePred P] (i j : I) :
    ((typeWords m).filter (fun w => P (w i))).card =
    ((typeWords m).filter (fun w => P (w j))).card := by
  classical
  let σ : Equiv.Perm I := Equiv.swap i j
  let φ : (I→β) → (I→β) := fun w => w ∘ σ
  have hIn (w : I→β) (h : ExactType m w) : ExactType m (φ w) :=
    fun b => (histogram_perm w σ b).trans (h b)
  have hInv (w : I→β) : φ (φ w)=w := by
    funext x
    change w (σ (σ x)) = _
    simp [σ]
  apply card_bij (fun w _ => φ w)
  · intro w hw
    refine mem_filter.mpr ⟨(mem_typeWords m _).mpr (hIn w ((mem_typeWords m _).mp (mem_filter.mp hw).1)),?_⟩
    have hh := (mem_filter.mp hw).2
    simpa [φ,σ]
  · intro x _ y _ h
    simpa only [hInv] using congrArg φ h
  · intro w hw
    refine ⟨φ w,mem_filter.mpr ⟨(mem_typeWords m _).mpr (hIn w ((mem_typeWords m _).mp (mem_filter.mp hw).1)),?_⟩,hInv w⟩
    have hh := (mem_filter.mp hw).2
    simpa [φ,σ]

/-- Exact one-position marginal of a uniform type class for an arbitrary
predicate on the alphabet (thus also for inherited helper bits / markers). -/
theorem exactType_position_event {I β : Type*} [Fintype I] [Fintype β] [DecidableEq I] [DecidableEq β]
    (m : β→ℕ) (P : β→Prop) [DecidablePred P] (i : I) :
    Fintype.card I * ((typeWords m).filter (fun w => P (w i))).card =
      (typeWords (I:=I) m).card * (∑ b ∈ univ.filter P, m b) := by
  classical
  have hmass :
      (∑ j : I, ((typeWords m).filter (fun w => P (w j))).card) =
      (∑ w ∈ typeWords (I:=I) m, (univ.filter (fun j => P (w j))).card) := by
    calc
      _ = ∑ j : I, ∑ w ∈ typeWords (I:=I) m, if P (w j) then 1 else 0 := by
        apply sum_congr rfl
        intro j _
        exact (Finset.sum_boole (R:=ℕ) (fun w => P (w j)) (typeWords (I:=I) m)).symm
      _ = ∑ w ∈ typeWords (I:=I) m, ∑ j : I, if P (w j) then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro w _
        exact Finset.sum_boole (R:=ℕ) (fun j => P (w j)) univ
  rw [sum_congr rfl (g:=fun _ => ((typeWords m).filter (fun w => P (w i))).card)
    (fun j _ => typeEvent_position_const m P j i)] at hmass
  rw [sum_const,nsmul_eq_mul,card_univ,
    sum_congr rfl (g:=fun _ => ∑ b∈univ.filter P, m b)
      (fun w hw => exactType_event_histogram ((mem_typeWords m w).mp hw) P),
    sum_const,nsmul_eq_mul] at hmass
  exact hmass

#print axioms exactType_position_event
end
end OSP.Frankl
