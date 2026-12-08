import CyclicValue

open scoped BigOperators
namespace OSP.HarmonicTuran
attribute [local instance] Classical.propDecidable

/-- Assign each missing pair to one of its blockers. The geometric lemma bounds each fiber. -/
theorem charge_bound {E B : Type*} [Fintype B] (missing : Finset E)
    (assign : E → B) (weight : E → ℝ)
    (budget : ∀ b : B, (∑ e ∈ missing.filter (fun e => assign e = b), weight e) ≤ 1) :
    (∑ e ∈ missing, weight e) ≤ (Fintype.card B : ℝ) := by
  classical
  calc
    _ = ∑ b : B, ∑ e ∈ missing.filter (fun e => assign e = b), weight e := by
      exact (Finset.sum_fiberwise _ _ _).symm
    _ ≤ ∑ _ : B, (1 : ℝ) := Finset.sum_le_sum (fun b _ => budget b)
    _ = _ := by simp

theorem linear_blocker_bound {n r : ℕ} {B : Type*} [Fintype B] (hr : 0 < r)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r+1)) (assign : (Fin n × Fin n) → B)
    (budget : ∀ b : B, (∑ e ∈ (increasingMissing G).filter (fun e => assign e = b),
      harmonic (e.2.val-e.1.val)) ≤ 1) :
    (∑ k ∈ Finset.Icc 1 ((n-1)/r), ((n-k*r : ℕ) : ℝ) * harmonic (k*r)) ≤
      (Fintype.card B : ℝ) := by
  rw [← exact_linear_value hr]
  refine (actual_linear_minimum hr G hG).trans ?_
  rw [linear_as_sum]
  exact charge_bound _ _ _ budget

theorem cycle_blocker_bound {n r : ℕ} {B : Type*} [Fintype B] (hn : 2 ≤ n) (hr : 0 < r)
    (hd : r ∣ n) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r+1)) (assign : (Fin n × Fin n) → B)
    (budget : ∀ b : B, (∑ e ∈ (increasingMissing G).filter (fun e => assign e = b),
      harmonic (cyclicDistance e.1 e.2)) ≤ 1) :
    ((n/r : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 ((n-1)/(2*r)), harmonic k) +
      (if 2*r ∣ n then 1 else 0) ≤ (Fintype.card B : ℝ) := by
  rw [← exact_cycle_value hn hr hd]
  refine (actual_cycle_minimum hn hr hd G hG).trans ?_
  rw [cycle_as_sum]
  exact charge_bound _ _ _ budget

#print axioms actual_linear_minimum
#print axioms actual_linear_unique
#print axioms exact_linear_value
#print axioms actual_cycle_minimum
#print axioms actual_cycle_unique
#print axioms exact_cycle_value
#print axioms linear_blocker_bound
#print axioms cycle_blocker_bound

end OSP.HarmonicTuran
