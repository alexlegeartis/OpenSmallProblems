import KPMeasure
import KPRational
import KPWallDerivative
open scoped MeasureTheory
open MeasureTheory
namespace OSP.KPWitness
noncomputable section

theorem len_is_lifted_distance (t : ℝ) :
    len t = dist (Z7 t 6) (Z7 t 1) := by
  unfold len
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [Z7, atHeight_distance_sq]

/-- The exact rational contraction of the note, with the usual six-dimensional wall
volume in the seven-dimensional lift. The Bool selects the two diagrams independently.
The only named input is the ordinary Euclidean affine area formula. -/
theorem published_wall_counterexample (hArea : AffineAreaFormula) :
    (∀ i j : Fin 9, dist (tgt i) (tgt j) ≤ dist (src i) (src j)) ∧
    (∀ i j : Fin 9, i < j → (dist (tgt i) (tgt j) = dist (src i) (src j) ↔ i.val+1=j.val)) ∧
    dist (tgt 1) (tgt 6) < dist (src 1) (src 6) ∧
    (∀ (b : Bool) (i : Fin 9), 0 < radSqR b i ∧ (radSqR b i : ℝ) = radSq b i) ∧
    ∀ b : Bool, ∃ T : ℝ, 0 ≤ T ∧ ∀ s > T, deriv (deriv (physicalJ b)) s < 0 := by
  refine ⟨metric_contraction,metric_tight_path,pair_strict,
    fun b i => ⟨rational_radius_pos b i,radius_cast b i⟩,?_⟩
  intro b
  obtain ⟨B,hB⟩ := indicator_bound b (weightParam_cont b)
  obtain ⟨M,hM⟩ := indicator_bound b (offset_cont b)
  refine ⟨max 0 (M+1),le_max_left _ _,fun s hs => ?_⟩
  letI := box_fin
  have heq : physicalJ b = OSP.KP.wallScalar (μ:=μKP) (Wgt b) (Off b) := by
    funext x
    exact chart_scalar_integral hArea b x
  rw [heq]
  exact OSP.KP.wallScalar_second_neg (Wgt b) (Off b) (wgt_measurable b) (off_measurable b)
    M B hB hM (wgt_nonneg b) (wgt_positive_measure b) ((le_max_right _ _).trans_lt hs)

#print axioms published_wall_counterexample
end
end OSP.KPWitness
