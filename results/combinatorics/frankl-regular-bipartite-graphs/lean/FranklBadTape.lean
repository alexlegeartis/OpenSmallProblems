import FranklOrbitApprox

open Finset
namespace OSP.Frankl.ReadScheme
noncomputable section

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β]

def badTapes (k : ℕ) (data : β→I→Prop) (q : P→β→ℚ) (η : ℝ) : Finset (P→Fin k→β) := by
  classical exact univ.filter (fun w=>¬TapeGood data q η w)

theorem bad_tape_mass (k : ℕ) (data : β→I→Prop) (q : P→β→ℚ)
    (hq : ∀ p b,0≤q p b) (hn : ∀ p,∑ b,q p b=1)
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ((∑ w ∈ badTapes k data q η, tapeWeight q w : ℚ):ℝ)
      ≤ (2*Fintype.card P*Fintype.card I:ℝ)*Real.exp (-(k:ℝ)*η^2/4) := by
  classical
  let A : P×I → (P→Fin k→β) → Prop := fun j w =>
    (k:ℝ)*η≤|(eventCount (fun b=>¬data b j.2) (w j.1):ℝ) -
      (k:ℝ)*(eventMean (q j.1) (fun b=>¬data b j.2):ℝ)|
  have hE : ((univ : Finset (P→Fin k→β)).filter (fun w=>¬TapeGood data q η w)) =
      univ.filter (fun w => ∃ j,A j w) := by
    ext w
    simp only [mem_filter,mem_univ,true_and,TapeGood,not_forall,not_lt,A,Prod.exists]
  rw [badTapes,hE]
  have hm (w : P→Fin k→β) : 0≤tapeWeight q w := by
    unfold tapeWeight wordWeight
    exact prod_nonneg fun p _ => prod_nonneg fun j _ => hq p (w p j)
  have hu := weighted_union_finite (tapeWeight q) hm A
  have hU : ((∑ w∈univ.filter (fun w=>∃ j,A j w),tapeWeight q w : ℚ):ℝ) ≤
      ∑ j,((∑ w∈univ.filter (A j),tapeWeight q w : ℚ):ℝ) := by exact_mod_cast hu
  apply hU.trans
  calc
    _ ≤ ∑ _j : P×I, 2*Real.exp (-(k:ℝ)*η^2/4) :=
      sum_le_sum fun j _ => pool_event_two_tails k q hq hn j.1 (fun b=>¬data b j.2) hη hη1
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]; ring

#print axioms bad_tape_mass
end
end OSP.Frankl.ReadScheme
