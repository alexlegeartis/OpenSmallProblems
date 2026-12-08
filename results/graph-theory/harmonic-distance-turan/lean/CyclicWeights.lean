import CyclicOffsets

open scoped BigOperators
namespace OSP.HarmonicTuran

noncomputable def secondDiff (w : ℕ → ℝ) (L : ℕ) :=
  w (L-1) - 2*w L + w (L+1)

noncomputable def cyclicCoeff (w : ℕ → ℝ) (r L : ℕ) :=
  if L = r then w (r-1) - w r else secondDiff w L

theorem finite_hinge (w : ℕ → ℝ) {d r : ℕ} (_hd : 0 < d) (hr : d ≤ r) :
    w d = w r +
      (∑ L ∈ Finset.Ico (d+1) r, secondDiff w L * ((L-d : ℕ) : ℝ)) +
        (w (r-1) - w r) * ((r-d : ℕ) : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    by_cases h : d = r
    · subst r
      simp
    · rw [Finset.sum_Ico_succ_top (by omega : d+1 ≤ r)]
      rw [ih]
      simp only [secondDiff, Nat.add_sub_cancel]
      push_cast [Nat.cast_sub hr, Nat.cast_sub (show d ≤ r+1 by omega)]
      ring

theorem cyclicCoeff_pos {r L : ℕ} (hL : 2 ≤ L) :
    0 < cyclicCoeff harmonic r L := by
  unfold cyclicCoeff
  have h : (0 : ℝ) < ((L-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L-1 by omega)
  have he : L-1+1 = L := by omega
  have he' : L-1+2 = L+1 := by omega
  split
  · rename_i hLr
    subst r
    simp only [harmonic]
    rw [← he] at hL ⊢
    rw [show (L-1+1)-1 = L-1 by omega]
    push_cast
    have hs : (0 : ℝ) < ((L-1 : ℕ) : ℝ)+1 := by positivity
    field_simp
    linarith
  · unfold secondDiff
    calc
      0 < 1 / (((L-1 : ℕ) : ℝ)) - 2 * (1 / (((L-1 : ℕ) : ℝ)+1)) +
          1 / (((L-1 : ℕ) : ℝ)+2) := by
        have hs : (0 : ℝ) < ((L-1 : ℕ) : ℝ)+1 := by positivity
        have ht : (0 : ℝ) < ((L-1 : ℕ) : ℝ)+2 := by positivity
        field_simp
        nlinarith
      _ = _ := by
        unfold harmonic
        rw [← Nat.cast_one, ← Nat.cast_two, ← Nat.cast_add, ← Nat.cast_add, he, he']


theorem finite_hinge_icc (w : ℕ → ℝ) {d r : ℕ} (hd : 0 < d) (hr : d ≤ r) :
    w d = w r + ∑ L ∈ Finset.Icc 2 r, cyclicCoeff w r L * ((L-d : ℕ) : ℝ) := by
  by_cases he : d = r
  · subst r
    have hz : (∑ L ∈ Finset.Icc 2 d, cyclicCoeff w d L * ((L-d : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro L hL
      rw [Nat.sub_eq_zero_of_le (Finset.mem_Icc.mp hL).2]
      simp
    rw [hz, add_zero]
  · have hs : Finset.Icc (d+1) r ⊆ Finset.Icc 2 r := by
      intro L hL
      rw [Finset.mem_Icc] at hL ⊢
      omega
    rw [← Finset.sum_subset hs (fun L hL hN => by
      have hh := Finset.mem_Icc.mp hL
      have h' : L ≤ d := by
        by_contra ht
        exact hN (Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
      simp [Nat.sub_eq_zero_of_le h'])]
    rw [show Finset.Icc (d+1) r = Finset.Ico (d+1) (r+1) by
      ext L; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    rw [Finset.sum_Ico_succ_top (by omega : d+1 ≤ r)]
    have hi : (∑ L ∈ Finset.Ico (d+1) r, cyclicCoeff w r L * ((L-d : ℕ) : ℝ)) =
        ∑ L ∈ Finset.Ico (d+1) r, secondDiff w L * ((L-d : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro L hL
      simp [cyclicCoeff, ne_of_lt (Finset.mem_Ico.mp hL).2]
    rw [hi]
    simpa [cyclicCoeff, add_assoc] using finite_hinge w hd hr

#print axioms finite_hinge_icc
#print axioms cyclicCoeff_pos
end OSP.HarmonicTuran
