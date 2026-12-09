import Mathlib.Tactic

open scoped BigOperators

namespace BorsukSevenSimplexWeights
noncomputable section

def weights (x : Fin 6 → ℝ) (M : ℝ) : Fin 7 → ℝ :=
  Fin.cases (1 - (∑ i, x i) / M) (fun i => x i / M)

lemma weights_nonneg {x : Fin 6 → ℝ} {M : ℝ}
    (h : 0 < M) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ M) :
    ∀ i, 0 ≤ weights x M i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [weights] using sub_nonneg.mpr ((div_le_one h).mpr hs)
  · simpa [weights] using div_nonneg (hx j) h.le

lemma weights_sum {x : Fin 6 → ℝ} (M : ℝ) :
    ∑ i, weights x M i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [weights, Fin.cases_zero, Fin.cases_succ, Finset.sum_div]
  ring

def vertex (M : ℝ) (i : Fin 7) (j : Fin 6) : ℝ :=
  if i = j.succ then M else 0

lemma mix_vertex {x : Fin 6 → ℝ} {M : ℝ} (h : M ≠ 0) (j : Fin 6) :
    ∑ i, weights x M i * vertex M i j = x j := by
  simp only [vertex, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    weights, Fin.cases_succ, div_mul_cancel₀ _ h]

#print axioms weights_nonneg
#print axioms weights_sum
#print axioms mix_vertex

end
end BorsukSevenSimplexWeights
