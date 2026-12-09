import AcuteSixInitial
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def tails (j : Fin 6) : Finset (Fin 6) := Finset.univ.erase j

theorem tails_card (j : Fin 6) : (tails j).card = 5 := by
  simp [tails,Finset.card_erase_of_mem]

def SixShiftAxes (j : Fin 6) (A a : ℝ) (x : Fin 6 → ℝ) : Prop :=
  0 ≤ a ∧ (∀ k ∈ tails j, a ≤ |x k|) ∧ 2*a+(∑ k ∈ tails j, (|x k|-a)) ≤ A

theorem transfer_to_tail {i j : Fin 6} {x : Fin 6 → ℝ} (hij : i ≠ j)
    (hx : CornerValid x) (hi : x i ≤ 0)
    (ht : blockHalf 6*x i ≤ x j-(∑ k ∈ others i j,x k)) :
    SixShiftAxes j (x j) (-x i) x := by
  let a := -x i
  have ha : 0 ≤ a := neg_nonneg.mpr hi
  have he (k : Fin 6) (hk : k ≠ i) : a ≤ x k := by
    dsimp [a]
    linarith only [hx.1 k i hk]
  have hh (k : Fin 6) (hk : k ∈ others i j) : |x k|=x k :=
    abs_of_nonneg (ha.trans (he k (mem_others.mp hk).2))
  have hsa : (∑ k ∈ tails j, (|x k|-a)) = (∑ k ∈ others i j,x k)-4*a := by
    have h := Finset.sum_erase_add (tails j) (fun k => |x k|-a)
      (show i ∈ tails j by simp [tails,hij])
    have he' : (tails j).erase i = others i j := by
      change others j i = others i j
      exact others_symm j i
    rw [he',abs_of_nonpos hi,sub_self,add_zero] at h
    rw [← h,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,others_card hij]
    have hs : (∑ k ∈ others i j, |x k|)=∑ k ∈ others i j,x k := Finset.sum_congr rfl hh
    rw [hs]
    norm_num
  change 0 ≤ a ∧ _ ∧ _
  refine ⟨ha,fun k _ => ?_,?_⟩
  · by_cases hk:k=i
    · simp [hk,abs_of_nonpos hi]
    · exact (he k hk).trans (le_abs_self _)
  · rw [hsa]
    norm_num [blockHalf] at ht
    dsimp [a]
    linarith only [ht]

theorem signed_abs_eq {m : ℕ} {e x : Fin m → ℝ} (hs : ∀ i, (e i)^2=1) (i : Fin m) :
    |signedFrame e x i|=|x i| := by
  rcases sq_eq_one_iff.mp (hs i) with h|h <;> simp [signedFrame,h]

theorem transfer_to_original_tail {i j : Fin 6} {e x : Fin 6 → ℝ} (hij : i ≠ j)
    (he : ∀ k, (e k)^2=1) (hx : CornerValid (signedFrame e x))
    (hi : signedFrame e x i ≤ 0)
    (ht : blockHalf 6*signedFrame e x i ≤ signedFrame e x j-
      (∑ k ∈ others i j,signedFrame e x k)) :
    SixShiftAxes j (e j*x j) (-signedFrame e x i) x := by
  have hw := transfer_to_tail hij hx hi ht
  simpa only [SixShiftAxes,signed_abs_eq he,show signedFrame e x j=e j*x j from rfl] using hw

#print axioms transfer_to_tail
#print axioms transfer_to_original_tail
end OSP.Borsuk
