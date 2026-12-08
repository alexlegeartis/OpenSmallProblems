import GaussianGrid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace OSP.GaussianArc

theorem gap_bound {m : ℕ} (η δ L c : ℝ) (h : Fin m → ℝ)
    (δpos : 0 < δ) (hupper : ∀ i, h i ≤ L)
    (hv : (1-δ) * ∑ i, h i ≤ (∑ i, h i)+(2-m*η)*L+c) :
    (m*(η-δ)-2)*L ≤ c := by
  have hs : ∑ i, h i ≤ (m:ℝ)*L := by
    calc
      _ ≤ ∑ _ : Fin m, L := Finset.sum_le_sum (fun i _ => hupper i)
      _ = _ := by simp [nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left hs δpos.le
  linarith

theorem choose_parameters (η : ℝ) (he : 0 < η) :
    ∃ (m : ℕ) (δ : ℝ), 0 < m ∧ 0 < δ ∧ 0 < (m : ℝ)*(η-δ)-2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / η)
  have hm' := (div_lt_iff₀ he).1 hm
  have hp : 0 < m := by
    by_contra! h; have : m = 0 := by omega
    simp [this] at hm'; linarith
  refine ⟨m, η/2, hp, by positivity, ?_⟩
  linarith

#print axioms gap_bound
#print axioms choose_parameters
end OSP.GaussianArc
