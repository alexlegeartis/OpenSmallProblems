import GaussianGap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace OSP.GaussianArc

/-- Cardinal interface: choose a finite bound for the radius cutoff; beyond it Vojta forces
every grid tuple into its specific nonzero polynomial's zero set. -/
theorem finite_gap_grid {K : Type*} [Field K] {m : ℕ} (η δ c : ℝ)
    (hδ : 0 < δ) (hc : 0 < (m:ℝ)*(η-δ)-2)
    (F : MvPolynomial (Fin m) K) (hF : F ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (R : ℝ), B < R → ∀ (T : Finset K),
      (∀ z : Fin m → K, (∀ i, z i ∈ T) → MvPolynomial.eval z F ≠ 0 →
        ∃ h : Fin m → ℝ, (∀ i, h i ≤ Real.log R) ∧
          (1-δ)*(∑ i, h i) ≤ (∑ i, h i)+(2-m*η)*Real.log R+c) →
      T.card ≤ F.totalDegree := by
  let B := Real.exp (max 0 (c/((m:ℝ)*(η-δ)-2)))
  have hB : 1 ≤ B := by
    dsimp [B]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro R hR T hall
  apply grid_card_le F hF
  intro z hz
  by_contra hne
  obtain ⟨h,hh,hv⟩ := hall z hz hne
  have hp : 0 < R := lt_of_le_of_lt (by linarith) hR
  have hlog := Real.log_lt_log (Real.exp_pos _) hR
  change Real.log (Real.exp _) < _ at hlog
  rw [Real.log_exp] at hlog
  have hbound : Real.log R ≤ c/((m:ℝ)*(η-δ)-2) := (le_div_iff₀ hc).2 (by
    rw [mul_comm]
    exact gap_bound η δ (Real.log R) c h hδ hh hv)
  exact (not_lt_of_ge hbound) ((le_max_right _ _).trans_lt hlog)

#print axioms finite_gap_grid
end OSP.GaussianArc
