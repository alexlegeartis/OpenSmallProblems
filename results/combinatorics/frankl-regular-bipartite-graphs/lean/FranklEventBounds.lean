import FranklPoolTail
import FranklWeights

open Finset
namespace OSP.Frankl

noncomputable def eventCount {β : Type*} {k : ℕ} (P : β→Prop) (w : Fin k→β) : ℕ := by
  classical exact (univ.filter fun j => P (w j)).card

noncomputable def eventMean {β : Type*} [Fintype β] (q : β→ℚ) (P : β→Prop) : ℚ := by
  classical exact ∑ b ∈ univ.filter P,q b

lemma eventMean_nonneg {β : Type*} [Fintype β] (q : β→ℚ) (P : β→Prop)
    (hq : ∀ b,0≤q b) : 0≤eventMean q P := by
  unfold eventMean
  exact sum_nonneg fun b _ => hq b

lemma eventMean_le_one {β : Type*} [Fintype β] (q : β→ℚ) (P : β→Prop)
    (hq : ∀ b,0≤q b) (h1 : ∑ b,q b=1) : eventMean q P≤1 := by
  unfold eventMean
  rw [← h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hq b

noncomputable def centeredIndicator {β : Type*} [Fintype β] (q : β→ℚ) (P : β→Prop) (b : β) : ℝ := by
  classical exact (if P b then 1 else 0) - (eventMean q P:ℝ)

lemma indicator_bounded {β : Type*} [Fintype β] {q : β→ℚ}
    (hq : ∀ b,0≤q b) (h1 : ∑ b,q b=1) (P : β→Prop) (b : β) :
    |centeredIndicator q P b|≤1 := by
  classical
  have hn : 0≤(eventMean q P:ℝ) := by exact_mod_cast eventMean_nonneg q P hq
  have hl : (eventMean q P:ℝ)≤1 := by exact_mod_cast eventMean_le_one q P hq h1
  simp only [centeredIndicator]
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma indicator_centered {β : Type*} [Fintype β] {q : β→ℚ}
    (h1 : ∑ b,q b=1) (P : β→Prop) :
    ∑ b,(q b:ℝ)*centeredIndicator q P b=0 := by
  classical
  have hsum : ∑ b,(q b:ℝ)=1 := by exact_mod_cast h1
  have hf : ∀ b, (q b:ℝ)*((if P b then 1 else 0)-(eventMean q P:ℝ)) =
      (if P b then (q b:ℝ) else 0) - (q b:ℝ)*(eventMean q P:ℝ) := by
    intro b
    split <;> ring
  simp only [centeredIndicator,hf,sum_sub_distrib,← sum_mul,hsum,one_mul, ← sum_filter]
  change (∑ b∈univ.filter P, (q b:ℝ))-(eventMean q P:ℝ)=0
  simp [eventMean]

lemma indicator_sum {β : Type*} [Fintype β] {k : ℕ}
    (q : β→ℚ) (P : β→Prop) (x : Fin k→β) :
    ∑ j,centeredIndicator q P (x j) =
      (eventCount P x:ℝ)-(k:ℝ)*(eventMean q P:ℝ) := by
  classical
  simp only [centeredIndicator,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  simp only [eventCount,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split <;> norm_num

lemma weighted_union_two {X : Type*} [Fintype X] (m : X→ℚ) (hm : ∀ x,0≤m x)
    (A B : X→Prop) [DecidablePred A] [DecidablePred B] :
    ∑ x ∈ univ.filter (fun x=>A x ∨ B x),m x ≤
       (∑ x∈univ.filter A,m x)+(∑ x∈univ.filter B,m x) := by
  classical
  simp only [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb,hm]

theorem pool_event_two_tails {P β : Type*} [Fintype P] [DecidableEq P]
    [Fintype β] [DecidableEq β] (k : ℕ) (q : P→β→ℚ)
    (hq : ∀ p b,0≤q p b) (h1 : ∀ p,∑ b,q p b=1)
    (p : P) (E : β→Prop) {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    ((∑ w ∈ (univ : Finset (P→Fin k→β)).filter (fun w =>
        (k:ℝ)*ε≤|(eventCount E (w p):ℝ)-(k:ℝ)*(eventMean (q p) E:ℝ)|),
      tapeWeight q w : ℚ) : ℝ) ≤ 2*Real.exp (-(k:ℝ)*ε^2/4) := by
  classical
  let f := centeredIndicator (q p) E
  let A := fun w : P→Fin k→β => (k:ℝ)*ε≤∑ j,f (w p j)
  let B := fun w : P→Fin k→β => (k:ℝ)*ε≤∑ j,-f (w p j)
  have hm (w : P→Fin k→β) : 0≤tapeWeight q w := prod_nonneg fun r _ => prod_nonneg fun j _ => hq r (w r j)
  have hA := one_pool_centered_tail k q hq h1 p f
    (indicator_bounded (hq p) (h1 p) E) (indicator_centered (h1 p) E) he he1
  have hB := one_pool_centered_tail k q hq h1 p (fun b => -f b)
    (fun b => by rw [abs_neg]; exact indicator_bounded (hq p) (h1 p) E b)
    (by simp only [mul_neg, sum_neg_distrib,indicator_centered (h1 p) E,f,neg_zero]) he he1
  have hU := weighted_union_two (tapeWeight q) hm A B
  have hE : (fun w : P→Fin k→β =>
        (k:ℝ)*ε≤|(eventCount E (w p):ℝ)-(k:ℝ)*(eventMean (q p) E:ℝ)|) =
      fun w => A w ∨ B w := by
    funext w
    apply propext
    simp only [A,B,f,indicator_sum,sum_neg_distrib,le_abs]
  have hFilt : ((univ : Finset (P→Fin k→β)).filter (fun w =>
        (k:ℝ)*ε≤|(eventCount E (w p):ℝ)-(k:ℝ)*(eventMean (q p) E:ℝ)|)) =
      univ.filter (fun w => A w ∨ B w) := by
    ext w
    simpa only [mem_filter,mem_univ,true_and] using Iff.of_eq (congrFun hE w)
  rw [hFilt]
  have hh : ((∑ x ∈ univ.filter (fun x => A x ∨ B x),tapeWeight q x : ℚ):ℝ) ≤
      (∑ x ∈ univ.filter A,tapeWeight q x : ℚ)+(∑ x ∈ univ.filter B,tapeWeight q x : ℚ) := by exact_mod_cast hU
  have hA' : ((∑ x∈univ.filter A,tapeWeight q x : ℚ):ℝ) ≤ Real.exp (-(k:ℝ)*ε^2/4) := hA
  have hB' : ((∑ x∈univ.filter B,tapeWeight q x : ℚ):ℝ) ≤ Real.exp (-(k:ℝ)*ε^2/4) := hB
  linarith

#print axioms pool_event_two_tails
end OSP.Frankl
