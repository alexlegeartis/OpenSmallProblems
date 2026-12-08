import NayarTkoczProduct
import NayarTkoczRadial
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem weightedBoxConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SFinite μ]
    (a : Fin n → E →L[ℝ] ℝ) {p : ℝ} (hp : 0 < p) (t : Coord n) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-energy (fun i => a i) p t x)) ∂μ) =
     ∫⁻ u, ENNReal.ofReal (weight p u) * μ (Box (fun i => a i) (t+u)) := by
  let D : Set (E × Coord n) := {z | z.1 ∈ Box (fun i => a i) (t+z.2)}
  let F : E × Coord n → ℝ≥0∞ :=
    D.indicator (fun z => ENNReal.ofReal (weight p z.2))
  have hd : MeasurableSet D := by
    have hD : D = ⋂ i, {z : E × Coord n | |a i z.1| ≤ Real.exp (t i+z.2 i)} := by
      ext z
      simp [D, Box]
    rw [hD]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((a i).continuous.abs.measurable.comp measurable_fst)
      (Real.continuous_exp.measurable.comp (measurable_const.add ((measurable_pi_apply i).comp measurable_snd)))
  have hm : Measurable F := ((weight_measurable p).comp measurable_snd).ennreal_ofReal.indicator hd
  calc
    _ = ∫⁻ x, ∫⁻ u, F (x,u) ∂volume ∂μ := by
      apply lintegral_congr
      intro x
      let r : Coord n := fun i => Real.exp (-t i) * |a i x|
      have hl : ∀ u : Coord n, x ∈ Box (fun i => a i) (t+u) ↔
        u ∈ Set.pi univ (fun i => {v : ℝ | r i ≤ Real.exp v}) := by
        intro u
        simp only [Box, mem_setOf_eq, mem_univ_pi, Pi.add_apply]
        apply forall_congr'
        intro i
        rw [Real.exp_add, ← div_le_iff₀' (Real.exp_pos (t i)), div_eq_inv_mul, ← Real.exp_neg]
      change _ = ∫⁻ u, {u | x ∈ Box (fun i => a i) (t+u)}.indicator
        (fun u => ENNReal.ofReal (weight p u)) u
      have he : {u | x ∈ Box (fun i => a i) (t+u)} =
          Set.pi univ (fun i => {v : ℝ | r i ≤ Real.exp v}) := Set.ext hl
      rw [he, lintegral_indicator (MeasurableSet.pi countable_univ
        (fun i _ => measurableSet_le measurable_const Real.continuous_exp.measurable))]
      exact (weightedPi hp r (fun i => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).symm
    _ = ∫⁻ z, F z ∂μ.prod volume := (lintegral_prod F hm.aemeasurable).symm
    _ = _ := by
      rw [lintegral_prod_symm' F hm]
      apply lintegral_congr
      intro u
      change (∫⁻ x, (Box (fun i => a i) (t+u)).indicator
        (fun _ => ENNReal.ofReal (weight p u)) x ∂μ) = _
      rw [lintegral_indicator_const (box_closed a (t+u)).measurableSet]

#print axioms weightedBoxConvolution
end
end OSP.NayarFull
