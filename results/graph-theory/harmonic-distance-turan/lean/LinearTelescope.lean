import WeightedIntervals
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace OSP.HarmonicTuran

def intervalCoeff (F : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  F (a+1) b - F a b - F (a+1) (b+1) + F a (b+1)

theorem telescope_range (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k+1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem telescope_icc (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (f k - f (k+1))) = f a - f (b+1) := by
  rw [show Finset.Icc a b = Finset.Ico a (b+1) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  simpa only [neg_sub_neg] using (Finset.sum_Ico_sub (fun k => - f k) (by omega : a ≤ b+1))

theorem reconstruct_weight (F : ℕ → ℕ → ℝ) (m i j : ℕ) (hj : j+1 ≤ m)
    (left : ∀ b, F 0 b = 0) (right : ∀ a, F a (m+1) = 0) :
    (∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.Icc (j+1) m, intervalCoeff F a b)
      = F (i+1) (j+1) := by
  calc
    _ = ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.Icc (j+1) m,
          ((F (a+1) b - F a b) - (F (a+1) (b+1) - F a (b+1))) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      unfold intervalCoeff
      ring
    _ = ∑ a ∈ Finset.range (i+1), (F (a+1) (j+1) - F a (j+1)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [telescope_icc (fun b => F (a+1) b - F a b) hj]
      simp [right]
    _ = _ := by
      rw [telescope_range (fun a => F a (j+1)), left, sub_zero]


noncomputable def boundary (m : ℕ) (w : ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a = 0 ∨ m < b then 0 else w (b-a)

theorem boundary_pos (m : ℕ) (w : ℕ → ℝ)
    (pos : ∀ d, 0 < d → 0 < w d)
    (dec : ∀ d, 0 < d → 0 < w d - w (d+1))
    (conv : ∀ d, 0 < d → 0 < w d - 2*w (d+1) + w (d+2))
    {a b : ℕ} (hab : a+1 < b) (hb : b ≤ m) :
    0 < intervalCoeff (boundary m w) a b := by
  let d := b - (a+1)
  have hd : 0 < d := by dsimp [d]; omega
  have h₁ : b-a = d+1 := by dsimp [d]; omega
  have h₂ : b+1-(a+1) = d+1 := by dsimp [d]; omega
  have h₃ : b+1-a = d+2 := by dsimp [d]; omega
  have hnb : ¬ m < b := not_lt.mpr hb
  by_cases ha : a = 0 <;> by_cases he : m < b+1
  · simpa [intervalCoeff, boundary, ha, he, hnb, d] using pos d hd
  · have hb1 : b - 1 + 1 = b := by omega
    simpa [intervalCoeff, boundary, ha, he, hnb, d, hb1] using dec d hd
  · simpa [intervalCoeff, boundary, ha, he, hnb, h₁] using dec d hd
  · simp [intervalCoeff, boundary, ha, he, hnb, h₁, h₂, h₃]
    linarith [conv d hd]

noncomputable def harmonic (d : ℕ) : ℝ := 1 / (d : ℝ)

theorem harmonic_boundary_pos {m a b : ℕ} (hab : a+1 < b) (hb : b ≤ m) :
    0 < intervalCoeff (boundary m harmonic) a b := by
  apply boundary_pos m harmonic _ _ _ hab hb
  · intro d hd; unfold harmonic; positivity
  · intro d hd
    have h : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : (0 : ℝ) < d + 1 := by positivity
    unfold harmonic
    push_cast
    field_simp
    linarith
  · intro d hd
    have h : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : (0 : ℝ) < d + 1 := by positivity
    have ht : (0 : ℝ) < d + 2 := by positivity
    unfold harmonic
    push_cast
    field_simp
    nlinarith

#print axioms reconstruct_weight
#print axioms harmonic_boundary_pos
end OSP.HarmonicTuran
