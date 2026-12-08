import FranklChernoff
import FranklTapeTypes

open Finset
namespace OSP.Frankl

theorem tape_marginal_single_pool {P β : Type*} [Fintype P] [DecidableEq P]
    [Fintype β] [DecidableEq β] {k : ℕ} (q : P→β→ℚ)
    (hnorm : ∀ p, ∑ b,q p b=1) (p : P) (bad : (Fin k→β)→Prop) [DecidablePred bad] :
    (∑ w ∈ (univ : Finset (P→Fin k→β)).filter (fun w => bad (w p)), tapeWeight q w) =
      ∑ x ∈ univ.filter bad, wordWeight (q p) x := by
  classical
  let g : P → (Fin k→β) → ℚ := fun r w =>
    if r=p then (if bad w then wordWeight (q r) w else 0) else wordWeight (q r) w
  have hgood (w : P→Fin k→β) (hw : bad (w p)) :
      (∏ r,g r (w r)) = tapeWeight q w := by
    unfold tapeWeight
    apply prod_congr rfl
    intro r _
    by_cases hr : r=p
    · subst r
      simp [g,hw]
    · simp [g,hr]
  have hbad (w : P→Fin k→β) (hw : ¬bad (w p)) :
      (∏ r,g r (w r)) = 0 :=
    prod_eq_zero (mem_univ p) (by simp [g,hw])
  have hleft : (∑ w ∈ (univ : Finset (P→Fin k→β)).filter (fun w=>bad (w p)), tapeWeight q w) =
      ∑ w : P→Fin k→β, ∏ r,g r (w r) := by
    rw [sum_filter]
    exact sum_congr rfl (fun w _ => by by_cases hw : bad (w p) <;> simp [hw,hgood,hbad])
  have htot (r : P) (hr : r≠p) : ∑ x,g r x = 1 := by
    simp only [g,hr,if_false]
    exact wordWeight_total (q r) (hnorm r)
  have hmid := Fintype.prod_sum g
  rw [hleft,← hmid]
  rw [prod_eq_single p]
  · simp [g,sum_filter]
  · intro b _ hb
    exact htot b hb
  · simp

lemma sum_word_real_cast {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
    (q : β → ℚ) (S : Finset (Fin k → β)) :
    ((∑ x∈S,wordWeight q x : ℚ) : ℝ) =
      ∑ x∈S, wordMass (fun b => (q b : ℝ)) x := by
  simp [wordMass,wordWeight]

theorem one_pool_centered_tail {P β : Type*} [Fintype P] [DecidableEq P]
    [Fintype β] [DecidableEq β] (k : ℕ) (q : P→β→ℚ)
    (h0 : ∀ p b, 0≤q p b) (hnorm : ∀ p, ∑ b,q p b=1)
    (p : P) (score : β→ℝ) (hf : ∀ b, |score b|≤1)
    (hc : ∑ b,(q p b:ℝ)*score b=0) {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    ((∑ w ∈ (univ : Finset (P→Fin k→β)).filter
      (fun w => (k:ℝ)*ε ≤ ∑ i,score (w p i)), tapeWeight q w : ℚ) : ℝ) ≤
      Real.exp (-(k:ℝ)*ε^2/4) := by
  classical
  rw [tape_marginal_single_pool q hnorm p (fun x => (k:ℝ)*ε≤∑ i,score (x i)),sum_word_real_cast]
  have hnorm' : ∑ b,(q p b:ℝ)=1 := by exact_mod_cast hnorm p
  exact word_upper_tail k (fun b => (q p b:ℝ)) score
    (by intro b; exact_mod_cast h0 p b) hnorm' hf hc he he1

#print axioms one_pool_centered_tail
end OSP.Frankl
