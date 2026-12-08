import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic
namespace OSP.GaussianArc
open Finset Fintype

theorem grid_card_le {K : Type*} [Field K] {m : ℕ} (F : MvPolynomial (Fin m) K) (hF : F≠0) (T : Finset K)
    (h : ∀ z : Fin m→K, (∀ i,z i∈T) → MvPolynomial.eval z F=0) :
    T.card ≤ F.totalDegree := by
  classical
  by_cases hne : T.Nonempty
  · have hf : (piFinset fun _ : Fin m=>T).filter (fun z => MvPolynomial.eval z F=0)
        = piFinset fun _ : Fin m=>T := by
      apply Finset.filter_eq_self.mpr
      intro z hz
      exact h z ((mem_piFinset.mp hz))
    have hcheck := MvPolynomial.schwartz_zippel_totalDegree hF T
    rw [hf] at hcheck
    have hq : ((piFinset fun _ : Fin m=>T).card : ℚ≥0)=(T.card:ℚ≥0)^m := by simp
    have hp : (0:ℚ≥0)<T.card := by exact_mod_cast Finset.card_pos.mpr hne
    rw [hq,div_self (pow_ne_zero _ hp.ne')] at hcheck
    have hk := (le_div_iff₀ hp).1 hcheck
    rw [one_mul] at hk
    exact_mod_cast hk
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

#print axioms grid_card_le
end OSP.GaussianArc
