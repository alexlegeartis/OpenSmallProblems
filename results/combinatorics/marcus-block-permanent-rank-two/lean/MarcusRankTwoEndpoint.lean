import MarcusPairFiveSix
open scoped BigOperators
open OSP.MarcusLarge OSP.MarcusPairFiveSix
namespace OSP.MarcusRankTwoEndpoint
noncomputable section

theorem per_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : β → β → ℂ) :
    per (fun i j => A (e i) (e j)) = per A := by
  unfold per
  apply Fintype.sum_equiv (e.permCongr)
  intro s
  apply Fintype.prod_equiv e
  intro i
  simp

theorem per_transpose {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ℂ) :
    per (fun i j => A j i) = per A := by
  unfold per
  refine Fintype.sum_bijective _ inv_involutive.bijective _ _ ?_
  intro s
  apply Fintype.prod_equiv s
  simp

theorem per_conj {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ℂ) :
    (starRingEnd ℂ) (per A) = per (fun i j => (starRingEnd ℂ) (A i j)) := by
  simp only [per,map_sum,map_prod]

theorem per_real {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ℂ)
    (h : ∀ i j, (starRingEnd ℂ) (A i j) = A j i) : (per A).im=0 := by
  have K : (starRingEnd ℂ) (per A) = per A := by
    rw [per_conj]
    simpa only [h] using per_transpose A
  have J := congrArg Complex.im K
  simp only [Complex.conj_im] at J
  linarith

theorem gram_flip {α : Type*} (a b : α → ℂ) (i j : α) :
    (starRingEnd ℂ) (gram a b i j) = gram a b j i := by
  simp [gram,map_add,map_mul,mul_comm]

theorem packets_flip {α β : Type*} [Fintype β] [DecidableEq β]
    (A : α × β → α × β → ℂ) (h : ∀ i j, (starRingEnd ℂ) (A i j)=A j i) (i j : α) :
    (starRingEnd ℂ) (packets A i j) = packets A j i := by
  unfold packets
  rw [per_conj]
  simpa only [h] using per_transpose (fun (t u : β) => A (j,t) (i,u))

theorem per_reindex_packets {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (e : β ≃ γ)
    (a b : α × γ → ℂ) :
    packets (gram (fun s : α × β => a (s.1,e s.2)) (fun s : α × β => b (s.1,e s.2))) =
      packets (gram a b) := by
  funext i j
  unfold packets
  exact per_equiv e (fun x y => gram a b (i,x) (j,y))

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
theorem one_column (A : α × β → α × β → ℂ) (hk : Fintype.card β=1) :
    per (packets A) = per A := by
  obtain ⟨b,hb⟩ := Fintype.card_eq_one_iff.mp hk
  let e : α ≃ α × β := ⟨fun i => (i,b), Prod.fst, fun _ => rfl,
    fun x => Prod.ext rfl (hb x.2).symm⟩
  have B (i j : α) : packets A i j = A (i,b) (j,b) := by
    letI : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp hk.le
    letI : Unique β := uniqueOfSubsingleton b
    simp [packets,per,Finset.univ_unique,hb (default : β)]
  rw [show packets A = (fun i j => A (i,b) (j,b)) by funext i j; exact B i j]
  exact per_equiv e A

theorem fin_two_transport [Nonempty α] (a b : α × β → ℂ)
    (hm : Fintype.card α=5 ∨ Fintype.card α=6) (hk : Fintype.card β=2) :
    (per (packets (gram a b))).re ≤ (per (gram a b)).re := by
  let e : Fin 2 ≃ β := (Fintype.equivFinOfCardEq hk).symm
  let u := fun s : α × Fin 2 => a (s.1,e s.2)
  let v := fun s : α × Fin 2 => b (s.1,e s.2)
  have J := pair_five_six_arbitrary u v hm
  have K : per (gram u v) = per (gram a b) :=
    per_equiv ((Equiv.refl α).prodCongr e) (gram a b)
  rw [K,per_reindex_packets e a b] at J
  exact J

/-- External input: only the small-block instances needed from Tubbenhauer, Theorem 1A.1. -/
def TubbenhauerSmall : Prop :=
  ∀ (a b : α × β → ℂ),
    (Fintype.card α ≤ 3 ∨ (Fintype.card α=4 ∧ Fintype.card β=2)) →
    (per (packets (gram a b))).re ≤ (per (gram a b)).re

theorem rank_two_all [Nonempty α] [Nonempty β]
    (external : TubbenhauerSmall (α:=α) (β:=β))
    (a b : α × β → ℂ) :
    (per (packets (gram a b))).re ≤ (per (gram a b)).re ∧
    (per (packets (gram a b))).im = 0 ∧ (per (gram a b)).im = 0 := by
  refine ⟨?_,per_real _ (packets_flip _ (gram_flip a b)),per_real _ (gram_flip a b)⟩
  have hp : 0 < Fintype.card β := Fintype.card_pos
  by_cases hk : Fintype.card β=1
  · rw [one_column _ hk]
  by_cases hm : Fintype.card α ≤ 3
  · exact external a b (Or.inl hm)
  by_cases ht : Fintype.card β=2
  · by_cases h4 : Fintype.card α=4
    · exact external a b (Or.inr ⟨h4,ht⟩)
    by_cases h56 : Fintype.card α=5 ∨ Fintype.card α=6
    · exact fin_two_transport a b h56 ht
    · exact comparison_large_arbitrary a b (Or.inr ⟨by omega,ht⟩)
  · exact comparison_large_arbitrary a b (Or.inl ⟨by omega,by omega⟩)

#print axioms rank_two_all
#print axioms fin_two_transport
#print axioms per_real
end
end OSP.MarcusRankTwoEndpoint
