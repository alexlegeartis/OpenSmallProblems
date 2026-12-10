import MarcusColorMoment
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace OSP.MarcusRadialNodes
noncomputable section

def node : Fin 7 → ℝ := ![0, 1/2, 1, 5/2, 5, 8, 20]
def mass : Fin 7 → ℝ :=
  ![317/2000, 656/1755, 31/114, 464/2625, 119/6750, 1/720, 1/1729000]

theorem node_nonneg (i : Fin 7) : 0 ≤ node i := by
  fin_cases i <;> norm_num [node]

theorem mass_pos (i : Fin 7) : 0 < mass i := by
  fin_cases i <;> norm_num [mass]

theorem factorial_moment (n : ℕ) (hn : n≤6) :
    ∑ i : Fin 7, mass i * node i^n = (n.factorial:ℝ) := by
  interval_cases n <;> norm_num [Fin.sum_univ_succ, node, mass, Nat.factorial]

#print axioms factorial_moment
end
end OSP.MarcusRadialNodes
