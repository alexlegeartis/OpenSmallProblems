import NayarTkoczCompact
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section
variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure RowChart (a : Fin n → E →L[ℝ] ℝ) (k : ℕ) where
  b : Fin k ↪ Fin n
  chart : E ≃ₗ[ℝ] Coord k
  coord : ∀ x i, chart x i = a (b i) x

def partialBox {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (t : Coord n) : Set E :=
  {x | ∀ j, |B.chart x j| ≤ Real.exp (t (B.b j))}

def chartExpand {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (t : Coord n)
    (k' : ℕ) : Coord n := fun i => if i ∈ Set.range B.b then t i else t i+k'

theorem box_expansion_mono {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (t : Coord n) :
    Monotone (fun j : ℕ => Box (fun i => a i) (chartExpand B t j)) := by
  intro j j' h x hx i
  apply (hx i).trans (Real.exp_le_exp.mpr _)
  unfold chartExpand
  split
  · rfl
  · gcongr

theorem box_expansion_iUnion {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (t : Coord n) :
    (⋃ j : ℕ, Box (fun i => a i) (chartExpand B t j)) = partialBox B t := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩ i
    simpa [B.coord, chartExpand, Set.mem_range_self] using hj (B.b i)
  · intro hx
    have hbound (i : Fin n) : ∃ j : ℕ, |a i x| ≤ Real.exp (t i+j) := by
      have hq := exists_nat_ge (Real.log (|a i x|+1)-t i)
      obtain ⟨j,hj⟩ := hq
      refine ⟨j,?_⟩
      have h1 : Real.log (|a i x|+1) ≤ t i+j := by linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      linarith
    choose j hj using hbound
    let J := ∑ i, j i
    refine ⟨J,?_⟩
    intro i
    unfold chartExpand
    split
    · rename_i hi
      obtain ⟨m,rfl⟩ := hi
      simpa [B.coord] using hx m
    · apply (hj i).trans (Real.exp_le_exp.mpr _)
      have hh : j i ≤ J := Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      gcongr

private def coordScale (v : Coord k) : Coord k ≃ₗ[ℝ] Coord k where
  toFun x i := Real.exp (v i) * x i
  invFun x i := Real.exp (-v i) * x i
  left_inv x := by
    ext i
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  right_inv x := by
    ext i
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

theorem coordScale_det (v : Coord k) :
    LinearMap.det (coordScale v).toLinearMap = Real.exp (∑ i, v i) := by
  classical
  have he : (coordScale v).toLinearMap = (Matrix.diagonal (fun i => Real.exp (v i))).toLin' := by
    ext x i
    simp [coordScale, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [he, LinearMap.det_toLin', Matrix.det_diagonal, Real.exp_sum]

def chartScale {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (d : Coord n) : E ≃ₗ[ℝ] E :=
  (B.chart.trans (coordScale (fun i => d (B.b i)))).trans B.chart.symm

theorem chartScale_det {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (d : Coord n) :
    LinearMap.det (chartScale B d).toLinearMap = Real.exp (∑ i, d (B.b i)) := by
  change LinearMap.det (B.chart.symm.toLinearMap.comp ((coordScale _).toLinearMap.comp B.chart.toLinearMap)) = _
  rw [← coordScale_det (fun i => d (B.b i))]
  simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj (coordScale (fun i => d (B.b i))).toLinearMap B.chart.symm

theorem chartScale_coord {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (d : Coord n) (x : E) (i : Fin k) :
    B.chart (chartScale B d x) i = Real.exp (d (B.b i)) * B.chart x i := by
  simp [chartScale, coordScale]

theorem chartScale_partialBox {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (t d : Coord n) :
    chartScale B d '' partialBox B t = partialBox B (t+d) := by
  rw [show chartScale B d '' partialBox B t = (chartScale B d).symm ⁻¹' partialBox B t from
    (chartScale B d).toEquiv.image_eq_preimage_symm _]
  ext x
  simp only [mem_preimage, partialBox, mem_setOf_eq]
  apply forall_congr'
  intro i
  have hh := chartScale_coord B d ((chartScale B d).symm x) i
  rw [LinearEquiv.apply_symm_apply] at hh
  rw [Pi.add_apply, Real.exp_add, mul_comm (Real.exp (t (B.b i))), hh, abs_mul,
     abs_of_pos (Real.exp_pos _), mul_le_mul_iff_right₀ (Real.exp_pos _)]

theorem chartScale_partialBox_measure {a : Fin n → E →L[ℝ] ℝ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (B : RowChart a k) (t d : Coord n) :
    μ (partialBox B (t+d)) = ENNReal.ofReal (Real.exp (∑ i, d (B.b i))) * μ (partialBox B t) := by
  rw [← chartScale_partialBox B t d]
  change μ ((chartScale B d).toLinearMap '' partialBox B t) = _
  rw [Measure.addHaar_image_linearMap μ, chartScale_det, abs_of_pos (Real.exp_pos _)]

theorem partialBox_properties {a : Fin n → E →L[ℝ] ℝ} [FiniteDimensional ℝ E]
    (B : RowChart a k) (t : Coord n) :
    IsCompact (partialBox B t) ∧ partialBox B t ∈ nhds (0 : E) := by
  let rows (i : Fin k) := a (B.b i)
  have hinj : RowInjective rows := fun x y h =>
    B.chart.injective (funext fun i => by rw [B.coord, B.coord]; exact congrFun h i)
  have he : partialBox B t = Box (fun i => rows i) (fun i => t (B.b i)) := by
    ext x
    simp [partialBox, Box, B.coord, rows]
  rw [he]
  exact ⟨box_compact rows hinj _, box_neighborhood rows _⟩

theorem box_ae_proportional_basisSum {a : Fin n → E →L[ℝ] ℝ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (d : Coord n) (c : ℝ≥0∞)
    (h : ∀ᵐ t : Coord n, μ (Box (fun i => a i) (t+d)) = c * μ (Box (fun i => a i) t))
    (B : RowChart a k) :
    c = ENNReal.ofReal (Real.exp (∑ i, d (B.b i))) := by
  let v (j : ℕ) : Coord n := fun i => if i ∈ Set.range B.b then 0 else j
  have hv (t : Coord n) (j : ℕ) : chartExpand B t j = t + v j := by
    ext i
    simp only [chartExpand, Pi.add_apply, v]
    split <;> simp_all
  have he (j : ℕ) : ∀ᵐ t : Coord n,
      μ (Box (fun i => a i) (chartExpand B (t+d) j)) =
        c * μ (Box (fun i => a i) (chartExpand B t j)) := by
    have h' := (measurePreserving_add_right (volume : Measure (Coord n)) (v j)).quasiMeasurePreserving.ae h
    filter_upwards [h'] with t ht
    rw [hv, hv, add_right_comm t d]
    exact ht
  obtain ⟨t,ht⟩ := (ae_all_iff.mpr he).exists
  have hP : μ (partialBox B (t+d)) = c * μ (partialBox B t) := by
    rw [← box_expansion_iUnion B (t+d), ← box_expansion_iUnion B t,
      (box_expansion_mono B (t+d)).measure_iUnion, (box_expansion_mono B t).measure_iUnion,
      ENNReal.mul_iSup]
    simp_rw [ht]
  have hpos : μ (partialBox B t) ≠ 0 :=
    (μ.measure_pos_of_mem_nhds (partialBox_properties B t).2).ne'
  have hfin : μ (partialBox B t) ≠ ∞ := (partialBox_properties B t).1.measure_ne_top
  exact (ENNReal.mul_left_inj hpos hfin).1 (hP.symm.trans (chartScale_partialBox_measure μ B t d))

#print axioms box_ae_proportional_basisSum
#print axioms chartScale_partialBox_measure
#print axioms chartScale_det
#print axioms chartScale_partialBox
#print axioms box_expansion_iUnion
end
end OSP.NayarFull
