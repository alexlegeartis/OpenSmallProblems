import KPSlice
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import KPJacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open scoped BigOperators MeasureTheory
open MeasureTheory
namespace OSP.KPWitness
noncomputable section

def normalizedH6 : Measure E7 :=
  ENNReal.ofReal (Real.pi^3/384) • μH[6]

/-- Standard affine area formula specialized to injective affine maps ℝ⁶ → ℝ⁷.
The raw Mathlib Hausdorff convention uses diameters to the sixth power;
the normalization is ω₆/2⁶ = π³/384. The two factors of source volume
are canonical Lebesgue coordinate measures in precisely the basis eWall. -/
def AffineAreaFormula : Prop :=
  ∀ (F : Slice → E7),
    Function.Injective F →
    (∀ (a c : ℝ) (x y : Slice), a+c=1 → F (a • x+c • y) = a • F x+c • F y) →
    ∀ S : Set Slice, MeasurableSet S →
      normalizedH6 (F '' S) =
        ENNReal.ofReal (Real.sqrt ((Matrix.gram ℝ (fun j => F (eWall j) - F 0)).det)) *
          ((volume : Measure U5).prod (volume : Measure ℝ)) S

def len (t : ℝ) : ℝ := ‖Z t 6 - Z t 1‖
def wallWeight (b : Bool) (t : ℝ) := jac b t / len t
def physicalJ (b : Bool) (s : ℝ) : ℝ :=
  ∫ t in Set.Icc (0:ℝ) 1, (normalizedH6 (physicalWall b t s)).toReal / len t

theorem weight_cont (b : Bool) : ContinuousOn (wallWeight b) Times := by
  unfold wallWeight len
  apply (jac_cont b).div ((continuous_Z 6 |>.sub (continuous_Z 1)).norm.continuousOn)
  intro t ht
  exact ne_of_gt (metric_len_pos t (by have := ht.1; linarith) (by have := ht.2; linarith))

theorem weight_pos (b : Bool) (t : ℝ) (ht : t ∈ Times) :
    0 < wallWeight b t := by
  have h0 : 0<t := by have := ht.1; linarith
  have h1 : t<1 := by have := ht.2; linarith
  exact div_pos (jac_pos b t h0 h1) (metric_len_pos t h0.le h1.le)

theorem physicalJ_integral (hArea : AffineAreaFormula) (b : Bool) (s : ℝ) :
    physicalJ b s =
      ∫ t in Times, ∫ u in Domain b t, wallWeight b t * chordLength b t s u := by
  unfold physicalJ
  have hsub : Times ⊆ Set.Icc (0:ℝ) 1 := by
    intro t ht
    exact ⟨by have := ht.1; linarith,by have := ht.2; linarith⟩
  have hcut : (∫ t in Set.Icc (0:ℝ) 1, (normalizedH6 (physicalWall b t s)).toReal / len t) =
      ∫ t in Times, (normalizedH6 (physicalWall b t s)).toReal / len t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_Icc.measurableSet hsub
    intro t ht
    rw [physicalWall_empty_outside b t s ht.1.1 ht.1.2 ht.2,measure_empty,ENNReal.toReal_zero,zero_div]
  rw [hcut]
  apply setIntegral_congr_fun isClosed_Icc.measurableSet
  intro t ht
  have h0 : 0<t := by have := ht.1; linarith
  have h1 : t<1 := by have := ht.2; linarith
  have hArea' := hArea (fullChart b t) (fullChart_injective b t h0 h1)
    (fun a c x y h => fullChart_aff b t a c x y h0 h1 h)
    (fiberSet b t s) (fiber_isClosed b t s ht).measurableSet
  change normalizedH6 ((fullChart b t) '' fiberSet b t s) = _ at hArea'
  change (normalizedH6 (physicalWall b t s)).toReal / len t = _
  rw [physicalWall_chart b t s h0 h1]
  change (normalizedH6 ((fullChart b t) '' fiberSet b t s)).toReal / len t = _
  rw [hArea',fiber_measure b t s ht, ENNReal.toReal_mul]
  have hj : 0 ≤ jac b t := (jac_pos b t h0 h1).le
  have hi : 0 ≤ ∫ u in Domain b t, chordLength b t s u :=
    integral_nonneg (fun _ => by unfold chordLength; positivity)
  change (ENNReal.ofReal (jac b t)).toReal * _ / _ =
    ∫ u in Domain b t, wallWeight b t * chordLength b t s u
  rw [ENNReal.toReal_ofReal hj, ENNReal.toReal_ofReal hi, integral_const_mul]
  unfold wallWeight
  ring

def Off (b : Bool) : Param → ℝ := Set.indicator (ParamDomain b) (offsetParam b)
def Wgt (b : Bool) : Param → ℝ := Set.indicator (ParamDomain b) (fun r => wallWeight b r.1)
def box5 : Set U5 := Set.Icc 0 (fun _ => 70)
def μKP : Measure Param := (volume : Measure Param).restrict AmbientBox

theorem box_fin : IsFiniteMeasure μKP := by
  refine ⟨?_⟩
  unfold μKP
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact AmbientBox).measure_lt_top

theorem weightParam_cont (b : Bool) :
    ContinuousOn (fun r : Param => wallWeight b r.1) TimeStrip :=
  (weight_cont b).comp continuous_fst.continuousOn (fun _ hx => hx)

theorem off_measurable (b : Bool) : Measurable (Off b) := by
  unfold Off
  classical
  rw [← Set.piecewise_eq_indicator]
  have hsub : ParamDomain b ⊆ TimeStrip := fun _ h => h.1
  exact ((offset_cont b).mono hsub).measurable_piecewise
    continuousOn_const (domain_closed b).measurableSet

theorem wgt_measurable (b : Bool) : Measurable (Wgt b) := by
  unfold Wgt
  classical
  rw [← Set.piecewise_eq_indicator]
  have hsub : ParamDomain b ⊆ TimeStrip := fun _ h => h.1
  exact ((weightParam_cont b).mono hsub).measurable_piecewise
    continuousOn_const (domain_closed b).measurableSet

theorem wgt_nonneg (b : Bool) (r : Param) : 0 ≤ Wgt b r := by
  unfold Wgt
  by_cases h : r ∈ ParamDomain b
  · rw [Set.indicator_of_mem h]
    exact (weight_pos b _ h.1).le
  · simp [Set.indicator_of_notMem h]

theorem indicator_bound {f : Param → ℝ} (b : Bool) (hf : ContinuousOn f TimeStrip) :
    ∃ B : ℝ, ∀ r, |Set.indicator (ParamDomain b) f r| ≤ B := by
  obtain ⟨c,hc⟩ := (domain_compact b).exists_bound_of_continuousOn (hf.mono fun _ h => h.1)
  refine ⟨max 0 c, fun r => ?_⟩
  by_cases hr : r ∈ ParamDomain b
  · rw [Set.indicator_of_mem hr]
    exact (by simpa [Real.norm_eq_abs] using hc r hr : |f r| ≤ c).trans (le_max_right _ _)
  · simp [Set.indicator_of_notMem hr]

theorem wgt_positive_measure (b : Bool) : 0 < μKP {r | 0 < Wgt b r} := by
  have hsub : MiddleBox ⊆ ({r | 0 < Wgt b r} : Set Param) := by
    intro r hr
    have h := box_subset_domain b hr
    change 0 < Wgt b r
    rw [Wgt,Set.indicator_of_mem h]
    exact weight_pos b _ h.1
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hmid : IsClosed MiddleBox := isClosed_Icc.prod isClosed_Icc
  rw [μKP,Measure.restrict_apply hmid.measurableSet,
    Set.inter_eq_left.mpr ((box_subset_domain b).trans (domain_subset_box b))]
  unfold MiddleBox
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc_pi]
  norm_num [Finset.prod_const]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) _

theorem chart_scalar_integral (hArea : AffineAreaFormula) (b : Bool) (s : ℝ) :
    physicalJ b s = ∫ r, 2 * Wgt b r * Real.sqrt (max 0 (s + Off b r)) ∂μKP := by
  let f := fun r : Param => 2 * Wgt b r * Real.sqrt (max 0 (s + Off b r))
  letI := box_fin
  have hfm : Measurable f :=
    (measurable_const.mul (wgt_measurable b)).mul
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.max (measurable_const.add (off_measurable b))))
  obtain ⟨B,hB⟩ := indicator_bound b (weightParam_cont b)
  obtain ⟨M,hM⟩ := indicator_bound b (offset_cont b)
  have hi : Integrable f μKP := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (C:=2*B*Real.sqrt (max 0 (s+M)))
      (ae_of_all _ fun r => ?_)
    have ha : 0 ≤ Wgt b r := wgt_nonneg b r
    have hb : Wgt b r ≤ B := (le_abs_self _).trans (hB r)
    have hc : Off b r ≤ M := (le_abs_self _).trans (hM r)
    have ht : 0 ≤ 2 * Wgt b r * Real.sqrt (max 0 (s + Off b r)) := by positivity
    rw [Real.norm_eq_abs,show f r = 2 * Wgt b r * Real.sqrt (max 0 (s+Off b r)) by rfl,abs_of_nonneg ht]
    gcongr <;> linarith
  rw [physicalJ_integral hArea]
  change _ = ∫ r in AmbientBox, f r
  have hi' : IntegrableOn f (Times ×ˢ box5) ((volume : Measure ℝ).prod (volume : Measure U5)) := by
    rw [← Measure.volume_eq_prod]
    exact hi
  rw [Measure.volume_eq_prod]
  change _ = ∫ r in Times ×ˢ box5, f r ∂(volume : Measure ℝ).prod (volume : Measure U5)
  rw [setIntegral_prod _ hi']
  apply setIntegral_congr_fun isClosed_Icc.measurableSet
  intro t ht
  have hsub : Domain b t ⊆ box5 := by
    intro u hu
    exact ⟨fun j => (domain_in_box b t ht hu j).1,fun j => (domain_in_box b t ht hu j).2⟩
  calc
    _ = ∫ u in Domain b t, f (t,u) := by
      apply setIntegral_congr_fun (domain_one_closed b t ht).measurableSet
      intro u hu
      have h : (t,u) ∈ ParamDomain b := ⟨ht,hu⟩
      simp only [f, Wgt, Off, Set.indicator_of_mem h, chordLength]
      ring
    _ = ∫ u in box5, f (t,u) := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_Icc.measurableSet hsub
      intro u hu
      have h : (t,u) ∉ ParamDomain b := fun h => hu.2 h.2
      simp [f,Wgt,Set.indicator_of_notMem h]

#print axioms physicalJ_integral
#print axioms chart_scalar_integral
#print axioms wgt_positive_measure
end
end OSP.KPWitness
