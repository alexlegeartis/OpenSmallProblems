import Mathlib.MeasureTheory.Integral.Pi
import NayarTkoczDensity
import NayarTkoczCompact
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section

private theorem rho_continuous (p : ℝ) : Continuous (rho p) := by
  unfold rho
  fun_prop

theorem rho_integrable {p : ℝ} (hp : 0 < p) : Integrable (rho p) := by
  refine ⟨(rho_continuous p).measurable.aestronglyMeasurable, ?_⟩
  change (∫⁻ u, ‖rho p u‖ₑ) < ∞
  simp_rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (rho_pos hp _)]
  rw [rho_mass hp]
  exact ENNReal.one_lt_top

def weight (p : ℝ) (u : Coord n) : ℝ := ∏ i, rho p (u i)

theorem weight_measurable (p : ℝ) : Measurable (weight (n := n) p) := by
  unfold weight
  exact Finset.measurable_fun_prod _ (fun i _ => (rho_continuous p).measurable.comp (measurable_pi_apply i))

theorem weightedPi {p : ℝ} (hp : 0 < p) (r : Coord n) (hr : ∀ i, 0 ≤ r i) :
    (∫⁻ u in Set.pi univ (fun i => {v : ℝ | r i ≤ Real.exp v}), ENNReal.ofReal (weight p u)) =
      ENNReal.ofReal (Real.exp (-∑ i, (r i)^p)) := by
  let S (i : Fin n) := {v : ℝ | r i ≤ Real.exp v}
  have hs : ∀ i, MeasurableSet (S i) :=
    fun i => measurableSet_le measurable_const Real.continuous_exp.measurable
  let f (i : Fin n) := (S i).indicator (rho p)
  have hf : ∀ i, Integrable (f i) := fun i => (rho_integrable hp).indicator (hs i)
  have hp' : Integrable (fun u : Coord n => ∏ i, f i (u i)) :=
    Integrable.fintype_prod hf
  have hne : ∀ u : Coord n, 0 ≤ ∏ i, f i (u i) :=
    fun u => Finset.prod_nonneg fun i _ => indicator_nonneg (fun _ _ => (rho_pos hp _).le) _
  have heq (u : Coord n) :
      (Set.pi univ S).indicator (fun u => ENNReal.ofReal (weight p u)) u =
        ENNReal.ofReal (∏ i, f i (u i)) := by
    by_cases hu : u ∈ Set.pi univ S
    · rw [indicator_of_mem hu]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact (indicator_of_mem (hu i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hu]
      have h : ∃ i, u i ∉ S i := by simpa [Set.mem_pi] using hu
      obtain ⟨i,hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have he (i : Fin n) : ∫ u, f i u = Real.exp (-((r i)^p)) := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun u => indicator_nonneg
      (fun _ _ => (rho_pos hp _).le) u)) (Real.exp_pos _).le).1
    rw [ofReal_integral_eq_lintegral_ofReal (hf i)
      (Filter.Eventually.of_forall fun u => indicator_nonneg (fun _ _ => (rho_pos hp _).le) u)]
    change (∫⁻ u, ENNReal.ofReal ((S i).indicator (rho p) u)) = _
    calc
      _ = ∫⁻ u, (S i).indicator (fun u => ENNReal.ofReal (rho p u)) u := by
        apply lintegral_congr
        intro u
        by_cases hu : u ∈ S i <;> simp [hu]
      _ = _ := (lintegral_indicator (hs i) _).trans (rho_threshold hp (hr i))
  rw [← lintegral_indicator (MeasurableSet.pi countable_univ (fun i _ => hs i))]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hp' (Filter.Eventually.of_forall hne),
    integral_fin_nat_prod_volume_eq_prod f]
  simp_rw [he]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

end
end OSP.NayarFull
