import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import NayarTkoczCompact
namespace OSP.NayarFull
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section

theorem expTail (c : ℝ) :
    (∫⁻ a in Ici c, ENNReal.ofReal (Real.exp (-a))) =
       ENNReal.ofReal (Real.exp (-c)) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi c)
    (Filter.Eventually.of_forall fun a => (Real.exp_pos (-a)).le), integral_exp_neg_Ioi]

theorem expSublevel {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {g : E → ℝ} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-g x)) ∂μ) =
      ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-b)) * μ {x | g x ≤ b} := by
  let F : E × ℝ → ℝ≥0∞ := {z : E × ℝ | g z.1 ≤ z.2}.indicator
    (fun z => ENNReal.ofReal (Real.exp (-z.2)))
  have hm : Measurable F :=
    (Real.continuous_exp.measurable.comp measurable_snd.neg).ennreal_ofReal.indicator
      (measurableSet_le (hg.comp measurable_fst) measurable_snd)
  calc
    _ = ∫⁻ x, ∫⁻ b, F (x,b) ∂volume ∂μ := by
      apply lintegral_congr
      intro x
      rw [← expTail (g x)]
      change _ = ∫⁻ b, (Ici (g x)).indicator (fun b => ENNReal.ofReal (Real.exp (-b))) b
      rw [lintegral_indicator measurableSet_Ici]
    _ = ∫⁻ z, F z ∂μ.prod volume := (lintegral_prod F hm.aemeasurable).symm
    _ = ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-b)) * μ {x | g x ≤ b} := by
      rw [lintegral_prod_symm' F hm]
      apply lintegral_congr
      intro b
      change (∫⁻ x, {x | g x ≤ b}.indicator (fun _ => ENNReal.ofReal (Real.exp (-b))) x ∂μ) = _
      rw [lintegral_indicator_const (measurableSet_le hg measurable_const)]

theorem energy_sublevel_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : Fin n → E →L[ℝ] ℝ) {p : ℝ} (hp : 0 < p) (t : Coord n) {v : ℝ}
    (hv : 0 < v) :
    μ {x | energy (fun i => a i) p t x ≤ v} =
      ENNReal.ofReal (v^((Module.finrank ℝ E : ℝ)/p)) * μ (Section (fun i => a i) p t) := by
  have he : {x | energy (fun i => a i) p t x ≤ v} =
      (fun x => (v^(1/p) : ℝ) • x) '' Section (fun i => a i) p t :=
    energy_sublevel (fun i => (a i).toLinearMap) hp t hv
  rw [he]
  change μ ((v^(1/p) : ℝ) • Section (fun i => a i) p t) = _
  rw [Measure.addHaar_smul μ, abs_of_pos (pow_pos (Real.rpow_pos_of_pos hv _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
  ring_nf

def radialConstant (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ b in Ioi 0, ENNReal.ofReal (Real.exp (-b) * b^q)

theorem energy_integral_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : Fin n → E →L[ℝ] ℝ) {p : ℝ} (hp : 0 < p) (t : Coord n)
    (hfinite : μ (Section (fun i => a i) p t) ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-energy (fun i => a i) p t x)) ∂μ) =
      radialConstant ((Module.finrank ℝ E : ℝ)/p) * μ (Section (fun i => a i) p t) := by
  let q : ℝ := (Module.finrank ℝ E : ℝ)/p
  have hg := actual_energy_continuous a hp.le t
  rw [expSublevel hg.measurable, radialConstant, ← lintegral_mul_const' _ _]
  · rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    have hzero : ∀ᵐ b : ℝ, b ≠ 0 := by simpa [ae_iff] using (measure_singleton (μ := volume) (0 : ℝ))
    filter_upwards [hzero] with b hb
    by_cases hbpos : 0 < b
    · rw [indicator_of_mem (show b ∈ Ioi (0:ℝ) from hbpos), energy_sublevel_measure μ a hp t hbpos,
        ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    · rw [indicator_of_notMem (show b ∉ Ioi (0:ℝ) from hbpos)]
      have hneg : b < 0 := lt_of_le_of_ne (le_of_not_gt hbpos) hb
      have hem : {x | energy (fun i => a i) p t x ≤ b} = ∅ := by
        ext x
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun hx => (not_lt_of_ge ((energy_nonneg (fun i => a i) p t x).trans hx)) hneg
      rw [hem, measure_empty, mul_zero]
  · exact hfinite

theorem radialConstant_eq_gamma {q : ℝ} (hq : 0 ≤ q) :
    radialConstant q = ENNReal.ofReal (Real.Gamma (1+q)) := by
  have hpos : 0 < 1+q := by positivity
  have hgamma : Real.Gamma (1+q) = ∫ b in Ioi 0, Real.exp (-b) * b^q := by
    rw [Real.Gamma_eq_integral hpos, show 1+q-1 = q by ring]
  have hint : IntegrableOn (fun b : ℝ => Real.exp (-b) * b^q) (Ioi 0) := by
    by_contra h
    have hz := integral_undef h
    rw [← hgamma] at hz
    exact (Real.Gamma_pos_of_pos hpos).ne' hz
  rw [radialConstant, ← ofReal_integral_eq_lintegral_ofReal hint, ← hgamma]
  filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with b hb
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hb.le _)

#print axioms radialConstant_eq_gamma
#print axioms energy_sublevel_measure
#print axioms expSublevel
end
end OSP.NayarFull
