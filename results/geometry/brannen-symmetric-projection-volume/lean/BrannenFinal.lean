import BrannenCauchy
import BrannenAttain

namespace OSP.Brannen
open MeasureTheory

lemma core_closed (n : ℕ) : IsClosed (core n) := by
  rw [core_eq_cubeSlab]
  exact cubeSlab_closed_general .. 

lemma core_compact (n : ℕ) : IsCompact (core n) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨core_closed n,core_bounded n⟩

lemma core_convex (n : ℕ) : Convex ℝ (core n) := by
  intro x hx y hy a b ha hb hab
  have h (s t : ℝ) (hs : |s|≤1) (ht : |t|≤1) : |a*s+b*t|≤1 := by
    calc
      _ ≤ |a*s|+|b*t| := abs_add_le ..
      _ = a*|s|+b*|t| := by simp [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hs ha)
          (mul_le_mul_of_nonneg_left ht hb)
      _ = 1 := by simpa using hab
  refine ⟨fun i => h (x i) (y i) (hx.1 i) (hy.1 i),?_⟩
  change |∑ i, (a*x i + b*y i)| ≤ 1
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact h _ _ hx.2 hy.2

lemma core_ball (n : ℕ) : Metric.ball (0 : Fin n → ℝ) (1/((n:ℝ)+1)) ⊆ core n := by
  intro x hx
  have hnorm : ‖x‖ < 1/((n:ℝ)+1) := by simpa [Metric.mem_ball,dist_zero_right] using hx
  have hc (i : Fin n) : |x i| ≤ 1/((n:ℝ)+1) :=
    (show ‖x i‖ ≤ ‖x‖ from norm_le_pi_norm x i).trans hnorm.le
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  refine ⟨fun i => (hc i).trans ((div_le_iff₀ hn).mpr (by simp)), ?_⟩
  calc
    _ ≤ ∑ i,|x i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin n,1/((n:ℝ)+1) := Finset.sum_le_sum (fun i _ => hc i)
    _ = (n:ℝ)/((n:ℝ)+1) := by simp [nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ 1 := (div_le_iff₀ hn).mpr (by simp)

lemma central_chart (n : ℕ) :
    (@liftCore n) ⁻¹' centeredAt n 0 = core n := by
  rw [centeredAt_zero]
  ext x
  exact lift_mem_centered

theorem core10_ratio_positive (h : CubeCDFTheorem) (hC : PairedChartCauchy) :
    0 < projectionRatio (core 10) := by
  have hD : projectionBody (core 10) =
      scaledSet (coordinateFacetVolume 9) (diagonalZonotope 10) := by
    unfold projectionBody
    rw [funext (core_brightness hC 9 (by decide)), bodyFromBrightness_diag]
    rw [(coreVolumes_exact h).2.2.2]
    norm_num
  unfold projectionRatio
  rw [hD, volume_scaledDiagonal 9 (by rw [(coreVolumes_exact h).2.2.2]; norm_num)]
  rw [show (volume (core 10)).toReal = coreVolume 10 by rfl,
    (coreVolumes_exact h).2.1, (coreVolumes_exact h).2.2.2]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal]

lemma split_component (x : Fin (5+5) → ℝ) (j : Fin 5 ⊕ Fin 5) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin 5 ⊕ Fin 5 => ℝ)
      (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin (5+5)).symm x j = x (finSumFinEquiv j) := by
  simpa using MeasurableEquiv.piCongrLeft_apply_apply
    (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin (5+5)).symm (β := fun _ => ℝ) x (finSumFinEquiv j)

lemma split_1 (x : Fin (5+5) → ℝ) (j : Fin 5) :
    (splitFin 5 5 x).1 j = x (finSumFinEquiv (Sum.inl j)) :=
  split_component x (Sum.inl j)

lemma split_2 (x : Fin (5+5) → ℝ) (j : Fin 5) :
    (splitFin 5 5 x).2 j = x (finSumFinEquiv (Sum.inr j)) :=
  split_component x (Sum.inr j)

lemma continuous_split : Continuous (splitFin 5 5) := by
  let e : Fin 5 ⊕ Fin 5 ≃ Fin 10 := finSumFinEquiv
  have h1 : (fun x : Fin 10 → ℝ => (splitFin 5 5 x).1) =
      fun x i => x (e (Sum.inl i)) := by
    funext x i
    exact split_1 x i
  have h2 : (fun x : Fin 10 → ℝ => (splitFin 5 5 x).2) =
      fun x i => x (e (Sum.inr i)) := by
    funext x i
    exact split_2 x i
  have c1 : Continuous (fun x : Fin 10 → ℝ => (splitFin 5 5 x).1) := by
    rw [h1]
    exact continuous_pi fun i => continuous_apply _
  have c2 : Continuous (fun x : Fin 10 → ℝ => (splitFin 5 5 x).2) := by
    rw [h2]
    exact continuous_pi fun i => continuous_apply _
  exact c1.prodMk c2

lemma product_core_cube : blockProduct (core 5) (core 5) ⊆ coordinateCube 10 := by
  intro x hx i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin (5+5)).surjective i
  cases j with
  | inl j => simpa only [split_1] using hx.1.1 j
  | inr j => simpa only [split_2] using hx.2.1 j

lemma product_core_compact : IsCompact (blockProduct (core 5) (core 5)) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨( (core_closed 5).prod (core_closed 5)).preimage continuous_split,?_⟩
  exact ((coordinateCube_eq 10).symm ▸
     (isCompact_Icc.isBounded : Bornology.IsBounded (Set.Icc _ _))).subset product_core_cube

lemma product_core_convex : Convex ℝ (blockProduct (core 5) (core 5)) := by
  intro x hx y hy a b ha hb hab
  change (splitFin 5 5 (a • x + b • y)).1 ∈ core 5 ∧
     (splitFin 5 5 (a • x + b • y)).2 ∈ core 5
  have h1 : (splitFin 5 5 (a • x + b • y)).1 =
      a • (splitFin 5 5 x).1 + b • (splitFin 5 5 y).1 := by
    funext j
    simp [split_1]
  have h2 : (splitFin 5 5 (a • x + b • y)).2 =
      a • (splitFin 5 5 x).2 + b • (splitFin 5 5 y).2 := by
    funext j
    simp [split_2]
  rw [h1,h2]
  exact ⟨core_convex 5 hx.1 hy.1 ha hb hab,core_convex 5 hx.2 hy.2 ha hb hab⟩

lemma product_core_ball :
    (0 : Fin 10 → ℝ) ∈ interior (blockProduct (core 5) (core 5)) := by
  have hc : Metric.ball (0 : Fin 5 → ℝ) (1/((5:ℝ)+1)) ⊆ core 5 := by
    exact core_ball 5
  have hsub : splitFin 5 5 ⁻¹' Set.prod
      (Metric.ball (0 : Fin 5 → ℝ) (1/((5:ℝ)+1)))
      (Metric.ball (0 : Fin 5 → ℝ) (1/((5:ℝ)+1))) ⊆ blockProduct (core 5) (core 5) :=
    fun _ hx => ⟨hc hx.1,hc hx.2⟩
  apply Set.mem_of_mem_of_subset ?_ (interior_mono hsub)
  have hopen : IsOpen (splitFin 5 5 ⁻¹' Set.prod
      (Metric.ball (0 : Fin 5 → ℝ) (1/((5:ℝ)+1)))
      (Metric.ball (0 : Fin 5 → ℝ) (1/((5:ℝ)+1)))) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage continuous_split
  rw [hopen.interior_eq]
  have hz1 : (splitFin 5 5 (0 : Fin 10 → ℝ)).1 = 0 := by funext j; simp [split_1]
  have hz2 : (splitFin 5 5 (0 : Fin 10 → ℝ)).2 = 0 := by funext j; simp [split_2]
  change (splitFin 5 5 (0 : Fin 10 → ℝ)).1 ∈ Metric.ball 0 (1/((5:ℝ)+1)) ∧
    (splitFin 5 5 (0 : Fin 10 → ℝ)).2 ∈ Metric.ball 0 (1/((5:ℝ)+1))
  rw [hz1,hz2]
  norm_num

lemma blockProduct_neg (x : Fin (5+5) → ℝ) :
    -x ∈ blockProduct (core 5) (core 5) ↔ x ∈ blockProduct (core 5) (core 5) := by
  change ((splitFin 5 5 (-x)).1 ∈ core 5 ∧ (splitFin 5 5 (-x)).2 ∈ core 5) ↔
    ((splitFin 5 5 x).1 ∈ core 5 ∧ (splitFin 5 5 x).2 ∈ core 5)
  have h1 : (splitFin 5 5 (-x)).1 = -(splitFin 5 5 x).1 := by funext j; simp [split_1]
  have h2 : (splitFin 5 5 (-x)).2 = -(splitFin 5 5 x).2 := by funext j; simp [split_2]
  rw [h1,h2]
  exact and_congr (core_neg _) (core_neg _)

/-- The canonical simplex in its linear coordinate chart, in which relative
section volumes are compared by the same fixed Lebesgue normalization. -/
theorem strict_against_maximum_central_sections (h : CubeCDFTheorem)
    (hC : PairedChartCauchy) (hP : PolytopeProductBrightness) :
    IsCompact (blockProduct (core 5) (core 5)) ∧
    Convex ℝ (blockProduct (core 5) (core 5)) ∧
    (0 : Fin 10 → ℝ) ∈ interior (blockProduct (core 5) (core 5)) ∧
    (∀ x : Fin 10 → ℝ, -x ∈ blockProduct (core 5) (core 5) ↔
      x ∈ blockProduct (core 5) (core 5)) ∧
    ∀ c ∈ simplexSection 10,
      (∀ d ∈ simplexSection 10,
        volume ((@liftCore 10) ⁻¹' centeredAt 10 d) ≤
          volume ((@liftCore 10) ⁻¹' centeredAt 10 c)) →
      projectionRatio ((@liftCore 10) ⁻¹' centeredAt 10 c) <
        projectionRatio (blockProduct (core 5) (core 5)) := by
  refine ⟨product_core_compact,product_core_convex,product_core_ball,blockProduct_neg,?_⟩
  intro c hc hm
  have h0 : 0 ∈ simplexSection 10 := by simp [simplexSection]
  obtain ⟨h_le,h_eq⟩ := centeredAt_unique_chart_max (m:=9) c hc
  have hz := h_eq (h_le.antisymm (hm 0 h0))
  subst c
  rw [central_chart]
  have hr := projection_counterexample_ratio h hC hP
  have hp := (lt_div_iff₀ (core10_ratio_positive h hC)).mp hr
  simpa using hp

#print axioms core_convex
#print axioms core_ball
#print axioms core10_ratio_positive
#print axioms strict_against_maximum_central_sections
end OSP.Brannen
