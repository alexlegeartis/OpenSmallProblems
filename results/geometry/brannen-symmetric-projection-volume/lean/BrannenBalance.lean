import BrannenCore
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace OSP.Brannen
open MeasureTheory
open scoped ENNReal

def boxFiber (a b t : ℝ) : Set ℝ :=
  {x | |x| ≤ a ∧ |t-x| ≤ b}

theorem boxFiber_interval (a b t : ℝ) :
    boxFiber a b t = Set.Icc (max (-a) (t-b)) (min a (t+b)) := by
  ext x
  change (|x| ≤ a ∧ |t-x| ≤ b) ↔
    (max (-a) (t-b) ≤ x ∧ x ≤ min a (t+b))
  simp only [abs_le, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨⟨h1,by linarith⟩,⟨h2,by linarith⟩⟩
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨⟨h1,h3⟩,⟨by linarith,by linarith⟩⟩

lemma boxFiber_bounds_difference (a b t : ℝ) :
    min a (t+b) - max (-a) (t-b) = min (2*min a b) (a+b-|t|) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    simp only [min_def,max_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos (le_of_not_ge ht)]
    simp only [min_def,max_def]
    split_ifs <;> linarith

theorem volume_boxFiber (a b t : ℝ) :
    volume (boxFiber a b t) = ENNReal.ofReal (min (2*min a b) (a+b-|t|)) := by
  rw [boxFiber_interval,Real.volume_Icc,boxFiber_bounds_difference]

theorem volume_boxFiber_le_balanced (a b t : ℝ) :
    volume (boxFiber a b t) ≤ volume (boxFiber ((a+b)/2) ((a+b)/2) t) := by
  rw [volume_boxFiber,volume_boxFiber,min_self]
  apply ENNReal.ofReal_le_ofReal
  apply le_min
  · calc
      min (2*min a b) (a+b-|t|) ≤ 2*min a b := min_le_left _ _
      _ ≤ 2*((a+b)/2) := by linarith [min_le_left a b,min_le_right a b]
  · calc
      min (2*min a b) (a+b-|t|) ≤ a+b-|t| := min_le_right _ _
      _ = (a+b)/2+(a+b)/2-|t| := by ring

theorem volume_boxFiber_lt_balanced {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : |t| < |a-b|) :
    volume (boxFiber a b t) < volume (boxFiber ((a+b)/2) ((a+b)/2) t) := by
  rw [volume_boxFiber,volume_boxFiber,min_self]
  have hn : 0 ≤ 2*min a b := by positivity
  have hcut : 2*min a b < a+b-|t| := by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at ht
      linarith
    · rw [min_eq_right hba]
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at ht
      linarith
  have hval : min (2*min a b) (a+b-|t|) = 2*min a b := min_eq_left hcut.le
  rw [hval]
  have hc : 2*min a b < min (2*((a+b)/2)) ((a+b)/2+(a+b)/2-|t|) :=
    lt_min (by linarith [abs_nonneg t]) (by linarith)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).2 hc

def chartBoxSlice {m : ℕ} (w : Fin m → ℝ) (a b : ℝ) :
    Set ((Fin m → ℝ) × ℝ) :=
  {z | (∀ i, |z.1 i| ≤ w i) ∧ z.2 ∈ boxFiber a b (-∑ i, z.1 i)}

theorem chartBoxSlice_closed {m : ℕ} (w : Fin m → ℝ) (a b : ℝ) :
    IsClosed (chartBoxSlice w a b) := by
  simp only [chartBoxSlice,boxFiber,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_le ?_ continuous_const).inter ?_
  · exact ((continuous_apply i).comp continuous_fst).abs
  · apply IsClosed.inter
    · exact isClosed_le continuous_snd.abs continuous_const
    · apply isClosed_le _ continuous_const
      apply Continuous.abs
      exact (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst).neg.sub
        continuous_snd

theorem volume_chartBoxSlice_le_balanced {m : ℕ} (w : Fin m → ℝ) (a b : ℝ) :
    volume (chartBoxSlice w a b) ≤
      volume (chartBoxSlice w ((a+b)/2) ((a+b)/2)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (chartBoxSlice_closed w a b).measurableSet,
    Measure.prod_apply (chartBoxSlice_closed w _ _).measurableSet]
  apply lintegral_mono
  intro z
  dsimp only []
  by_cases hz : ∀ i, |z i| ≤ w i
  · have he (u v : ℝ) : Prod.mk z ⁻¹' chartBoxSlice w u v =
        boxFiber u v (-∑ i, z i) := by
      ext x
      change ((∀ i, |z i| ≤ w i) ∧ x ∈ boxFiber u v (-∑ i,z i)) ↔ _
      exact and_iff_right hz
    rw [he, he]
    exact volume_boxFiber_le_balanced _ _ _
  · have he (u v : ℝ) : Prod.mk z ⁻¹' chartBoxSlice w u v = ∅ := by
      ext x
      change ((∀ i, |z i| ≤ w i) ∧ x ∈ boxFiber u v (-∑ i,z i)) ↔ False
      exact ⟨fun h => hz h.1, False.elim⟩
    rw [he, he]

theorem volume_chartBoxSlice_lt_balanced {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    volume (chartBoxSlice w a b) <
      volume (chartBoxSlice w ((a+b)/2) ((a+b)/2)) := by
  let E : Set (Fin m → ℝ) :=
    {z | (∀ i, |z i| < w i) ∧ |-(∑ i, z i)| < |a-b|}
  have hp : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let widths : Fin (m+1) → ℝ := Fin.snoc w |a-b|
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ widths Finset.univ_nonempty
  have hi0 : 0 < widths i := Fin.lastCases (by simpa [widths] using hp)
    (fun j => by simpa [widths] using hw j) i
  let d := widths i / ((m:ℝ)+2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdm : (m:ℝ)*d < widths i := by
    have h : d*((m:ℝ)+2)=widths i := div_mul_cancel₀ _ (by positivity)
    linarith
  have hdi : d < widths i := by
    have h : d*((m:ℝ)+2)=widths i := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h, hd, mul_nonneg (show (0:ℝ) ≤ m by positivity) hd.le]
  have hbox : Set.Icc (fun _ : Fin m => -d) (fun _ => d) ⊆ E := by
    intro z hz
    have hz' (j : Fin m) : |z j| ≤ d := abs_le.mpr ⟨hz.1 j,hz.2 j⟩
    change (∀ j, |z j| < w j) ∧ |-(∑ j,z j)| < |a-b|
    refine ⟨fun j => (hz' j).trans_lt (hdi.trans_le ?_), ?_⟩
    · simpa [widths] using hi j.castSucc (Finset.mem_univ _)
    · rw [abs_neg]
      calc
        |∑ j,z j| ≤ ∑ j, |z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (m:ℝ)*d := by
          simpa [Finset.sum_const] using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hz' j)
        _ < widths i := hdm
        _ ≤ |a-b| := by simpa [widths] using hi (Fin.last m) (Finset.mem_univ _)
  have hEpos : (volume : Measure (Fin m → ℝ)) E ≠ 0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono hbox)
    rw [Real.volume_Icc_pi]
    rw [pos_iff_ne_zero,Finset.prod_ne_zero_iff]
    intro j _
    rw [←pos_iff_ne_zero, ENNReal.ofReal_pos]
    linarith
  let T := chartBoxSlice w a b
  let T' := chartBoxSlice w ((a+b)/2) ((a+b)/2)
  have hm : MeasurableSet T := (chartBoxSlice_closed w a b).measurableSet
  have hm' : MeasurableSet T' := (chartBoxSlice_closed w _ _).measurableSet
  have hfin : (volume : Measure ((Fin m → ℝ) × ℝ)) T ≠ ∞ := by
    apply ne_of_lt
    calc
      volume T ≤ volume (Set.prod (Set.Icc (-w) w) (Set.Icc (-a) a)) := by
        apply measure_mono
        intro z hz
        change ((∀ i, |z.1 i| ≤ w i) ∧ |z.2| ≤ a ∧ _) at hz
        exact ⟨⟨fun i => (abs_le.mp (hz.1 i)).1,fun i => (abs_le.mp (hz.1 i)).2⟩,
          abs_le.mp hz.2.1⟩
      _ < ∞ := by
        rw [Measure.volume_eq_prod]
        have eq : ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
              (Set.prod (Set.Icc (-w) w) (Set.Icc (-a) a)) =
              volume (Set.Icc (-w) w) * volume (Set.Icc (-a) a) :=
          Measure.prod_prod _ _
        rw [eq,Real.volume_Icc_pi,Real.volume_Icc]
        exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hh (z : Fin m → ℝ) (hz : ∀ i, |z i| ≤ w i) (u v : ℝ) :
      Prod.mk z ⁻¹' chartBoxSlice w u v = boxFiber u v (-∑ i, z i) := by
    ext x
    change ((∀ i, |z i| ≤ w i) ∧ x ∈ boxFiber u v (-∑ i,z i)) ↔ _
    exact and_iff_right hz
  have he (z : Fin m → ℝ) (hz : ¬∀ i, |z i| ≤ w i) (u v : ℝ) :
      Prod.mk z ⁻¹' chartBoxSlice w u v = ∅ := by
    ext x
    change ((∀ i, |z i| ≤ w i) ∧ x ∈ boxFiber u v (-∑ i,z i)) ↔ False
    exact ⟨fun h => hz h.1, False.elim⟩
  change volume T < volume T'
  rw [Measure.volume_eq_prod,Measure.prod_apply hm,Measure.prod_apply hm']
  rw [Measure.volume_eq_prod,Measure.prod_apply hm] at hfin
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
    (measurable_measure_prodMk_left hm').aemeasurable hfin ?_ hEpos ?_
  · apply Filter.Eventually.of_forall
    intro z
    dsimp only [T,T']
    by_cases hz : ∀ i, |z i| ≤ w i
    · rw [hh z hz, hh z hz]
      exact volume_boxFiber_le_balanced _ _ _
    · rw [he z hz,he z hz]
  · apply Filter.Eventually.of_forall
    intro z hz
    change (∀ i, |z i| < w i) ∧ |-(∑ i, z i)| < |a-b| at hz
    dsimp only [T,T']
    rw [hh _ (fun i => (hz.1 i).le),hh _ (fun i => (hz.1 i).le)]
    exact volume_boxFiber_lt_balanced ha hb hz.2

#print axioms volume_chartBoxSlice_lt_balanced
#print axioms volume_chartBoxSlice_le_balanced
#print axioms volume_boxFiber_le_balanced
#print axioms volume_boxFiber_lt_balanced
end OSP.Brannen
