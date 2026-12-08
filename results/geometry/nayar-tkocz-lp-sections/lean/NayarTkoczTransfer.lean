import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import NayarTkoczConvolution
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def LogConcave {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → ℝ≥0∞) : Prop :=
  ∀ s t : V, ∀ l : ℝ, 0 < l → l < 1 →
    f s^(1-l) * f t^l ≤ f ((1-l) • s + l • t)

def LogBMInput : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (K L : Set E), IsCompact K → IsCompact L → Convex ℝ K → Convex ℝ L →
    (∀ x : E, -x ∈ K ↔ x ∈ K) → (∀ x : E, -x ∈ L ↔ x ∈ L) →
    K ∈ nhds (0 : E) → L ∈ nhds (0 : E) →
    ∀ l : ℝ, 0 < l → l < 1 → μ K^(1-l) * μ L^l ≤ μ (Wulff l K L)

def PrekopaInput : Prop :=
  ∀ {n : ℕ} (f : Coord n × Coord n → ℝ≥0∞),
    Measurable f → LogConcave f →
    (∀ t, (∫⁻ u, f (t,u)) ≠ ∞) → LogConcave (fun t => ∫⁻ u, f (t,u))

theorem boxVolume_logConcave (bm : LogBMInput) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : Fin n → E →L[ℝ] ℝ) (ha : RowInjective a) :
    LogConcave (fun t => μ (Box (fun i => a i) t)) := by
  intro s t l hl hl'
  apply le_trans (bm μ _ _ (box_compact a ha s) (box_compact a ha t)
    (box_convex a s) (box_convex a t) (box_neg a s) (box_neg a t)
    (box_neighborhood a s) (box_neighborhood a t) l hl hl')
  exact measure_mono (wulff_subset_box (fun i => (a i).toLinearMap) s t hl.le hl'.le)

theorem density_logconcave {p : ℝ} (hp : 0 < p) (s t : ℝ) {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    rho p s^(1-l) * rho p t^l ≤ rho p ((1-l)*s+l*t) := by
  have hmix := convexOn_exp.2 (mem_univ (p*s)) (mem_univ (p*t)) (sub_nonneg.mpr hl'.le) hl.le
    (show 1 - l + l = 1 by ring)
  simp only [smul_eq_mul] at hmix
  have he : (1-l)*(p*s-Real.exp (p*s))+l*(p*t-Real.exp (p*t)) ≤
      p*((1-l)*s+l*t)-Real.exp (p*((1-l)*s+l*t)) := by
    rw [show p*((1-l)*s+l*t) = (1-l)*(p*s)+l*(p*t) by ring]
    nlinarith only [hmix]
  unfold rho
  rw [Real.mul_rpow hp.le (Real.exp_pos _).le, Real.mul_rpow hp.le (Real.exp_pos _).le,
    mul_mul_mul_comm, ← Real.rpow_add hp, show 1-l+l = 1 by ring, Real.rpow_one]
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply Real.exp_le_exp.mpr
  simpa only [mul_comm (1-l), mul_comm l] using he

theorem weight_logConcave {p : ℝ} (hp : 0 < p) :
    LogConcave (fun u : Coord n => ENNReal.ofReal (weight p u)) := by
  intro s t l hl hl'
  have nn (u : Coord n) : ENNReal.ofReal (weight p u) =
      ∏ i, ENNReal.ofReal (rho p (u i)) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (rho_pos hp (u i)).le)
  dsimp only
  rw [nn s, nn t, nn ((1-l) • s + l • t),
    ← ENNReal.prod_rpow_of_nonneg (sub_nonneg.mpr hl'.le),
    ← ENNReal.prod_rpow_of_nonneg hl.le, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i _
  rw [ENNReal.ofReal_rpow_of_nonneg (rho_pos hp (s i)).le (sub_nonneg.mpr hl'.le),
    ENNReal.ofReal_rpow_of_nonneg (rho_pos hp (t i)).le hl.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (rho_pos hp (s i)).le _)]
  exact ENNReal.ofReal_le_ofReal (density_logconcave hp (s i) (t i) hl hl')

theorem boxVolume_measurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SFinite μ]
    (a : Fin n → E →L[ℝ] ℝ) :
    Measurable (fun t => μ (Box (fun i => a i) t)) := by
  let D : Set (Coord n × E) := {z | z.2 ∈ Box (fun i => a i) z.1}
  have hD : D = ⋂ i, {z : Coord n × E | |a i z.2| ≤ Real.exp (z.1 i)} := by
    ext z
    simp [D, Box]
  have hd : MeasurableSet D := by
    rw [hD]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((a i).continuous.abs.measurable.comp measurable_snd)
      (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp measurable_fst))
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hd
  convert hf.lintegral_prod_right' (ν := μ) using 1
  funext t
  change _ = ∫⁻ x, (Box (fun i => a i) t).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ
  rw [lintegral_indicator_const (box_closed a t).measurableSet, one_mul]

theorem nayar_tkocz_section_logConcave (bm : LogBMInput) (prekopa : PrekopaInput)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : Fin n → E →L[ℝ] ℝ) (ha : RowInjective a) {p : ℝ} (hp : 0 < p) :
    LogConcave (fun t => μ (Section (fun i => a i) p t)) := by
  let B (t : Coord n) := μ (Box (fun i => a i) t)
  let S (t : Coord n) := μ (Section (fun i => a i) p t)
  let W (u : Coord n) := ENNReal.ofReal (weight p u)
  let f (z : Coord n × Coord n) := W z.2 * B (z.1+z.2)
  let G := radialConstant ((Module.finrank ℝ E : ℝ)/p)
  have hGform : G = ENNReal.ofReal (Real.Gamma (1+(Module.finrank ℝ E : ℝ)/p)) :=
    radialConstant_eq_gamma (by positivity)
  have hGpos : 0 < G := by
    rw [hGform, ENNReal.ofReal_pos]
    exact Real.Gamma_pos_of_pos (by positivity)
  have hGfin : G ≠ ∞ := by simp [hGform]
  have hSfin (t) : S t ≠ ∞ := (section_compact a ha hp t).measure_ne_top
  have hf : Measurable f := ((weight_measurable p).comp measurable_snd).ennreal_ofReal.mul
    ((boxVolume_measurable μ a).comp (measurable_fst.add measurable_snd))
  have hfLC : LogConcave f := by
    intro s t l hl hl'
    have hw := weight_logConcave (n := n) hp s.2 t.2 l hl hl'
    have hb := boxVolume_logConcave bm μ a ha (s.1+s.2) (t.1+t.2) l hl hl'
    simp only [f, ENNReal.mul_rpow_of_nonneg _ _ hl.le,
      ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hl'.le)]
    rw [mul_mul_mul_comm]
    have hlin : (1-l) • (s.1+s.2) + l • (t.1+t.2) =
        ((1-l) • s + l • t).1 + ((1-l) • s + l • t).2 := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_add]
      abel
    rw [← hlin]
    exact mul_le_mul' hw hb
  have hI t : (∫⁻ u, f (t,u)) = G * S t :=
    (weightedBoxConvolution μ a hp t).symm.trans (energy_integral_radial μ a hp t (hSfin t))
  have hLC := prekopa f hf hfLC (fun t => by
    rw [hI]
    exact ENNReal.mul_ne_top hGfin (hSfin t))
  intro s t l hl hl'
  specialize hLC s t l hl hl'
  simp only [hI, ENNReal.mul_rpow_of_nonneg _ _ hl.le,
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hl'.le)] at hLC
  rw [mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hGpos.ne' hGfin,
    show 1-l+l = 1 by ring, ENNReal.rpow_one] at hLC
  exact (ENNReal.mul_le_mul_iff_left hGpos.ne' hGfin).1 (by simpa [mul_comm] using hLC)

#print axioms nayar_tkocz_section_logConcave
end
end OSP.NayarFull
