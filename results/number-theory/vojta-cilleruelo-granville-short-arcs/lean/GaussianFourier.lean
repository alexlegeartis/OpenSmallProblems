import GaussianArc
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace OSP.GaussianArc
open MeasureTheory
noncomputable section

def squarePolynomial (S : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ S, c k * Complex.exp ((2*Real.pi*(k:ℝ)^2*θ : ℝ) * Complex.I)

def SquareWindowFourier : Prop :=
  ∀ α : ℝ, α < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
    ∀ (S : Finset ℕ) (c : ℕ → ℂ),
      (∀ k ∈ S, (N:ℝ) ≤ k ∧ (k:ℝ) ≤ N + (N:ℝ)^α) →
      (∫ θ in Set.Icc (0:ℝ) 1, ‖squarePolynomial S c θ‖^4) ≤
        C * (∫ θ in Set.Icc (0:ℝ) 1, ‖squarePolynomial S c θ‖^2)^2

/-- Cilleruelo–Granville, arXiv:math/0608109v1, §5 equivalence
of Conjectures 13 and 14 and §6 Theorem 16 (Conjecture 13 implies 19). -/
def CillerueloGranvilleTransfer : Prop := UniformShortArcs → SquareWindowFourier

theorem vojta_square_frequency_bound (hV : GaussianProductVojta)
    (hCG : CillerueloGranvilleTransfer) : SquareWindowFourier :=
  hCG (cilleruelo_granville_short_arc hV)

#print axioms vojta_square_frequency_bound
end
end OSP.GaussianArc
