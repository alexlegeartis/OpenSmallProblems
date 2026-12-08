import KPPhysical
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open scoped BigOperators MeasureTheory
open MeasureTheory
namespace OSP.KPWitness
noncomputable section

abbrev U5 := Fin 5 → ℝ
abbrev WallSlice := U5 × ℝ

def fiberSet (b : Bool) (t s : ℝ) : Set WallSlice :=
 {w | w.1 ∈ Domain b t ∧ w.2^2 ≤ s + offsetParam b (t,w.1)}
def chordLength (b : Bool) (t s : ℝ) (u : U5) : ℝ :=
  2 * Real.sqrt (max 0 (s + offsetParam b (t,u)))

theorem domain_one_closed (b : Bool) (t : ℝ) (ht : t ∈ Times) : IsClosed (Domain b t) := by
  have hh : Domain b t = (fun u => (t,u)) ⁻¹' ParamDomain b := by
    ext u
    exact ⟨fun h => ⟨ht,h⟩, fun h => h.2⟩
  rw [hh]
  exact (domain_closed b).preimage (continuous_const.prodMk continuous_id)

theorem domain_one_compact (b : Bool) (t : ℝ) (ht : t ∈ Times) : IsCompact (Domain b t) := by
  refine (isCompact_Icc (a := (0:U5)) (b := fun _ => 70)).of_isClosed_subset (domain_one_closed b t ht) ?_
  exact fun u h => ⟨fun j => (domain_in_box b t ht h j).1,fun j => (domain_in_box b t ht h j).2⟩

theorem offset_one_cont (b : Bool) (t : ℝ) (ht : t ∈ Times) :
    Continuous (fun u => offsetParam b (t,u)) := by
  rw [← continuousOn_univ]
  exact (offset_cont b).comp ((continuous_const.prodMk continuous_id).continuousOn)
    (fun _ _ => ht)

theorem length_one_cont (b : Bool) (t s : ℝ) (ht : t ∈ Times) :
    Continuous (chordLength b t s) := by
  unfold chordLength
  exact continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.max (continuous_const.add (offset_one_cont b t ht))))

theorem fiber_isClosed (b : Bool) (t s : ℝ) (ht : t ∈ Times) :
    IsClosed (fiberSet b t s) :=
  ((domain_one_closed b t ht).preimage continuous_fst).inter
  (isClosed_le (continuous_snd.pow 2) (continuous_const.add ((offset_one_cont b t ht).comp continuous_fst)))

theorem height_volume (z : ℝ) :
    (volume : Measure ℝ) {v | v^2 ≤ z} = ENNReal.ofReal (2*Real.sqrt (max 0 z)) := by
  by_cases hz : 0 ≤ z
  · have hh : {v : ℝ | v^2 ≤ z} = Set.Icc (-Real.sqrt z) (Real.sqrt z) := by
      ext v
      change v^2 ≤ z ↔ -Real.sqrt z ≤ v ∧ v ≤ Real.sqrt z
      nth_rw 1 [← Real.sq_sqrt hz]
      rw [← sq_abs v,
        sq_le_sq₀ (abs_nonneg v) (Real.sqrt_nonneg _),abs_le]
    rw [hh,Real.volume_Icc,max_eq_right hz]
    congr 1
    ring
  · have hh : {v : ℝ | v^2 ≤ z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      change v^2 ≤ z at hv
      nlinarith [sq_nonneg v]
    simp [hh,max_eq_left (le_of_not_ge hz)]

theorem fiber_measure (b : Bool) (t s : ℝ) (ht : t ∈ Times) :
    ((volume : Measure U5).prod (volume : Measure ℝ)) (fiberSet b t s) =
      ENNReal.ofReal (∫ u in Domain b t, chordLength b t s u) := by
  rw [Measure.prod_apply (fiber_isClosed b t s ht).measurableSet,
    ofReal_integral_eq_lintegral_ofReal
      ((length_one_cont b t s ht).continuousOn.integrableOn_compact (domain_one_compact b t ht))
      (ae_of_all _ fun u => by unfold chordLength; positivity),
    ← lintegral_indicator (domain_one_closed b t ht).measurableSet]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Domain b t
  · have he : Prod.mk u ⁻¹' fiberSet b t s = {v | v^2 ≤ s + offsetParam b (t,u)} := by
      ext v
      simp [fiberSet,hu]
    rw [he,Set.indicator_of_mem hu,height_volume]
    rfl
  · have he : Prod.mk u ⁻¹' fiberSet b t s = ∅ := by
      ext v
      simp [fiberSet,hu]
    simp [he,Set.indicator_of_notMem hu]

#print axioms fiber_measure
end
end OSP.KPWitness
