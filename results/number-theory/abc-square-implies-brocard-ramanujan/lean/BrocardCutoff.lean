import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
namespace OSP.Brocard

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cutoff_base : 4*256^1024 < Nat.factorial 1024 := by decide

theorem cutoff {n : ℕ} (h : 1024 ≤ n) : 4*256^n < Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => exact cutoff_base
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      4*(256^n*256) = 256*(4*256^n) := by ring
      _ < 256*n.factorial := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (n+1)*n.factorial := Nat.mul_le_mul_right _ (by omega)

#print axioms cutoff
end OSP.Brocard
