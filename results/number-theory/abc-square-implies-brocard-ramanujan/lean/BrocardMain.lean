import BrocardFinite
import BrocardReduction
namespace OSP.Brocard

/-- The exact classification, under the explicit coefficient-one square bound. -/
theorem abc_square_implies_brocard_ramanujan (hABC : ABCSquare) (n m : ℕ) :
    n.factorial+1=m^2 ↔
    (n=4 ∧ m=5) ∨ (n=5 ∧ m=11) ∨ (n=7 ∧ m=71) := by
  constructor
  · intro h
    exact finite_solutions (brocard_cutoff hABC h) h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

#print axioms abc_square_implies_brocard_ramanujan
end OSP.Brocard
