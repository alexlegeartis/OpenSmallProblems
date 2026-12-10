import MarcusTiltRotate
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped BigOperators
open OSP.MarcusTiltRotate
namespace OSP.MarcusTiltAffine
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem gram_affine (a b : α → ℂ) (u v : ℂ)
    (huv : Complex.normSq u+Complex.normSq v=1)
    (hab : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (r : ℝ) (hr : r ≤ ∑ i, Complex.normSq (coord1 u v (a i) (b i))) :
    (((Fintype.card α+1).factorial : ℕ) : ℝ) * Real.exp (-(Fintype.card α:ℝ)) *
      (r + 4/5 - (Fintype.card α:ℝ)/2) ≤
      (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))).re := by
  let n : ℝ := Fintype.card α
  let Q : ℝ := ∑ i, Complex.normSq (coord1 u v (a i) (b i))
  change r ≤ Q at hr
  have J := gram_tilt_direction a b u v huv hab
  have hb : r + 4/5 - n/2 ≤ Real.exp (Q-n/2-(Real.log 2-1/2)) := by
    have H := Real.add_one_le_exp (Q-n/2-(Real.log 2-1/2))
    have L := Real.log_two_lt_d9
    linarith
  have H := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (((Fintype.card α+1).factorial : ℕ) : ℝ) * Real.exp (-n))
  refine H.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  have E : -n+(Q-n/2-(Real.log 2-1/2))=Q-(3/2)*n-(Real.log 2-1/2) := by ring
  rw [E]
  exact J

#print axioms gram_affine
end
end OSP.MarcusTiltAffine
