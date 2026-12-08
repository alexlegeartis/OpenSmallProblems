import NayarTkoczDubuc
import NayarTkoczChart
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section
variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem section_image {a : Fin n → E →L[ℝ] ℝ} {d : Coord n} (L : E ≃ₗ[ℝ] E)
    (hL : ∀ i x, a i (L x) = Real.exp (d i) * a i x) (p : ℝ) (t : Coord n) :
    L '' Section (fun i => a i) p t = Section (fun i => a i) p (t+d) := by
  have hE (x : E) : energy (fun i => a i) p (t+d) (L x) = energy (fun i => a i) p t x := by
    unfold energy
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hL, abs_mul, abs_of_pos (Real.exp_pos _), Pi.add_apply, ← mul_assoc, ← Real.exp_add,
      show -(t i+d i)+d i = -t i by ring]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change energy (fun i => a i) p (t+d) (L y) ≤ 1
    rw [hE]
    exact hy
  · intro hx
    refine ⟨L.symm x, ?_, L.apply_symm_apply x⟩
    change energy (fun i => a i) p t (L.symm x) ≤ 1
    rw [← hE, LinearEquiv.apply_symm_apply]
    exact hx

theorem basisSums_smul {a : Fin n → E →L[ℝ] ℝ} {d : Coord n}
    (hs : BasisSums (a := a) d) (r : ℝ) :
    BasisSums (a := a) (r • d) := by
  intro k₁ k₂ B₁ B₂
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hs B₁ B₂]

theorem nayar_tkocz_section_eq_iff_basisSums (bm : LogBMInput) (dubuc : DubucInput)
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : Fin n → E →L[ℝ] ℝ) (ha : RowInjective a)
    {p : ℝ} (hp : 0 < p) (s t : Coord n) {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    let V (t : Coord n) := μ (Section (fun i => a i) p t)
    V s^(1-l) * V t^l = V ((1-l) • s+l • t) ↔ BasisSums (a := a) (t-s) := by
  let V (t : Coord n) := μ (Section (fun i => a i) p t)
  let d := t-s
  let m := (1-l) • s+l • t
  change V s^(1-l) * V t^l = V m ↔ _
  have hVpos z : 0 < V z := μ.measure_pos_of_mem_nhds (section_neighborhood a hp z)
  have hVfin z : V z ≠ ∞ := (section_compact a ha hp z).measure_ne_top
  constructor
  · intro he
    let B (z : Coord n) := μ (Box (fun i => a i) z)
    let W (z : Coord n) := ENNReal.ofReal (weight p z)
    let I (z : Coord n) := ∫⁻ x, W x * B (z+x)
    let G := radialConstant ((Module.finrank ℝ E : ℝ)/p)
    have hGform : G = ENNReal.ofReal (Real.Gamma (1+(Module.finrank ℝ E : ℝ)/p)) :=
      radialConstant_eq_gamma (by positivity)
    have hGpos : 0 < G := by
      rw [hGform, ENNReal.ofReal_pos]
      exact Real.Gamma_pos_of_pos (by positivity)
    have hGfin : G ≠ ∞ := by simp [hGform]
    have hI z : I z = G * V z :=
      (weightedBoxConvolution μ a hp z).symm.trans (energy_integral_radial μ a hp z (hVfin z))
    have hIpos z : 0 < I z := by
      rw [hI]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hGpos.ne' (hVpos z).ne')
    have hIfin z : I z ≠ ∞ := by
      rw [hI]
      exact ENNReal.mul_ne_top hGfin (hVfin z)
    have hIeq : I s^(1-l) * I t^l = I m := by
      rw [hI, hI, hI, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hl'.le),
        ENNReal.mul_rpow_of_nonneg _ _ hl.le, mul_mul_mul_comm,
        ← ENNReal.rpow_add _ _ hGpos.ne' hGfin, show 1-l+l = 1 by ring, ENNReal.rpow_one, he]
    obtain ⟨c,hc⟩ := dubuc_alignment dubuc B W (boxVolume_logConcave bm μ a ha)
      (weight_logConcave hp) (fun z => μ.measure_pos_of_mem_nhds (box_neighborhood a z))
      (fun z => (box_compact a ha z).measure_ne_top)
      (fun z => ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => rho_pos hp (z i)))
      (fun _ => ENNReal.ofReal_ne_top)
      (boxVolume_measurable μ a) (weight_measurable p).ennreal_ofReal
      (fun {x y} hxy {l} h h' => weight_strict hp hxy h h')
      s t l hl hl' (hIpos s) (hIfin s) (hIpos t) (hIfin t) hIeq
    intro k₁ k₂ B₁ B₂
    exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1
      ((box_ae_proportional_basisSum μ d c hc B₁).symm.trans (box_ae_proportional_basisSum μ d c hc B₂)))
  · intro hs
    obtain ⟨k,⟨B⟩⟩ := rowChart_exists a ha
    let q := ∑ i, d (B.b i)
    have hV (r : ℝ) : V (s+r • d) = ENNReal.ofReal (Real.exp (r*q)) * V s := by
      let L := chartScale B (r • d)
      have himg := section_image L (chartScale_all_rows B (basisSums_smul hs r)) p s
      have he : V (s+r • d) = μ (L.toLinearMap '' Section (fun i => a i) p s) := by
        change μ (Section (fun i => a i) p (s+r • d)) = _
        rw [← himg]
        rfl
      rw [he, Measure.addHaar_image_linearMap μ, chartScale_det, abs_of_pos (Real.exp_pos _)]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, q, V]
    have ht : t = s+(1:ℝ) • d := by simp [d, sub_eq_add_neg, add_comm, add_left_comm]
    have hm : m = s+l • d := by
      simp only [m, d, smul_sub]
      have he : s = (1-l) • s + l • s := by rw [← add_smul, show 1-l+l = 1 by ring, one_smul]
      nth_rewrite 2 [he]
      abel
    nth_rewrite 1 [ht]
    rw [hm, hV 1, hV l, one_mul, ENNReal.mul_rpow_of_nonneg _ _ hl.le,
      ← mul_left_comm (ENNReal.ofReal (Real.exp q)^l), ← ENNReal.rpow_add _ _ (hVpos s).ne' (hVfin s),
      show 1-l+l = 1 by ring, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul, mul_comm q l]

#print axioms nayar_tkocz_section_eq_iff_basisSums
end
end OSP.NayarFull
