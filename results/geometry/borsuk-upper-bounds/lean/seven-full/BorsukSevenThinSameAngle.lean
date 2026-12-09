import BorsukSevenThinActualPoint

open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

private theorem splitEnergy (x : Fin 6 → ℝ) :
    energy x = (x 0)^2 + ∑ i : Fin 5, (x i.succ)^2 := by
  unfold energy
  exact Fin.sum_univ_succ _

private theorem splitDot (x y : Fin 6 → ℝ) :
    coordinatesDot x y = x 0*y 0 + ∑ i : Fin 5, x i.succ*y i.succ := by
  unfold coordinatesDot
  exact Fin.sum_univ_succ _

/-- Unit coordinate vectors lying on the same side of the angular cutoff. -/
theorem thin_same_sign_dot {x y : Fin 6 → ℝ} {C : ℝ}
    (ex : energy x = 1) (ey : energy y = 1) (hC : 0 ≤ C)
    (hs : (C ≤ x 0 ∧ C ≤ y 0) ∨ (x 0 ≤ -C ∧ y 0 ≤ -C)) :
    2*C^2-1 ≤ coordinatesDot x y := by
  have hsum : 2*C ≤ |x 0+y 0| := by
    rcases hs with h|h
    · rw [abs_of_nonneg (by linarith [h.1,h.2])]
      linarith [h.1,h.2]
    · rw [abs_of_nonpos (by linarith [h.1,h.2])]
      linarith [h.1,h.2]
  have hsq := (sq_le_sq₀ (by linarith : 0 ≤ 2*C) (abs_nonneg (x 0+y 0))).2 hsum
  rw [sq_abs] at hsq
  have hi : ∀ i : Fin 5, -(x i.succ)^2 - (y i.succ)^2 ≤ 2*(x i.succ*y i.succ) :=
    fun i => by nlinarith only [sq_nonneg (x i.succ + y i.succ)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hh
  rw [splitEnergy] at ex ey
  rw [splitDot]
  nlinarith only [hsq, hh, ex, ey]

#print axioms thin_same_sign_dot
end OSP.Borsuk.ThinCertificate
