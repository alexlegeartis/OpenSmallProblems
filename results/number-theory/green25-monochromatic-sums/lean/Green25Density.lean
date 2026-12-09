import Green25WordCount

open scoped BigOperators
namespace OSP.Green25

theorem residue_rare_count (H m d k : ℕ) (hk : k+1 ≤ m) (hd : 0 < d)
    (u : ℝ) (hu : 0 ≤ u) :
    (((Finset.univ : Finset (Fin (H*(2^m)^d))).filter
       (fun x : Fin (H*(2^m)^d) => normAt m d x.val k ≤ (d:ℝ)/4-Real.sqrt (d*u))).card : ℝ) ≤
      (H*(2^m)^d : ℕ) * Real.exp (-8*u) := by
  classical
  unfold normAt
  rw [count_word_property H d (2^m) (Nat.two_pow_pos m)
    (fun a => (∑ i, |normalizedRemainder (a i) k|) ≤ (d:ℝ)/4-Real.sqrt (d*u))]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fullCentered_lower_tail m k d hk hd u hu) (by positivity)

theorem residue_upper_count (H m d k : ℕ) (hk : k+1 ≤ m) (hd : 0 < d)
    (u : ℝ) (hu : 0 ≤ u) :
    (((Finset.univ : Finset (Fin (H*(2^m)^d))).filter
       (fun x : Fin (H*(2^m)^d) => (d:ℝ)/4+Real.sqrt (d*u) ≤ normAt m d x.val k)).card : ℝ) ≤
      (H*(2^m)^d : ℕ) * Real.exp (-8*u) := by
  classical
  unfold normAt
  rw [count_word_property H d (2^m) (Nat.two_pow_pos m)
    (fun a => (d:ℝ)/4+Real.sqrt (d*u) ≤ ∑ i, |normalizedRemainder (a i) k|)]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fullCentered_upper_tail m k d hk hd u hu) (by positivity)

theorem residue_close_count (H m d k : ℕ) (hk : k+1 ≤ m)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (((Finset.univ : Finset (Fin (H*(2^m)^d))).filter
      (fun x : Fin (H*(2^m)^d) => 8*δ*(d:ℝ) ≤ (closeCount m d x.val k δ : ℝ))).card : ℝ) ≤
      (H*(2^m)^d : ℕ) * Real.exp (-δ*d) := by
  classical
  unfold closeCount
  rw [count_word_property H d (2^m) (Nat.two_pow_pos m)
    (fun a => 8*δ*(d:ℝ) ≤ ((Finset.univ.filter fun i : Fin d => |normalizedRemainder (a i) k| < δ).card : ℝ))]
  push_cast
  rw [mul_assoc (H:ℝ) (((2:ℝ)^m)^d) (Real.exp (-δ*d))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := binary_cube_count_tail (nearLevel m k δ) d δ hδ (by
    simpa only [Fintype.card_fin,Nat.cast_pow] using nearLevel_card m k hk δ hδ)
  simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  have he (f : Fin d → Fin (2^m)) :
    ((Finset.univ.filter fun i : Fin d => |normalizedRemainder (f i : ℕ) k| < δ).card : ℝ) =
        ∑ i, if f i ∈ nearLevel m k δ then (1:ℝ) else 0 := by
    simp only [nearLevel,Finset.mem_filter,Finset.mem_univ,true_and,← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  simpa only [he] using h

#print axioms residue_rare_count
#print axioms residue_upper_count
#print axioms residue_close_count
end OSP.Green25
