import BrannenChart
import Mathlib.Topology.Semicontinuity.Basic

namespace OSP.Brannen
open MeasureTheory
open scoped ENNReal

theorem widthChart_closed {n : ℕ} (w : Fin (n+1) → ℝ) :
    IsClosed (widthChart w) := by
  simp only [widthChart,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const).inter ?_
  exact isClosed_le (continuous_finsetSum _ (fun i _ => continuous_apply i)).abs continuous_const

theorem widthChart_mono {n : ℕ} {w v : Fin (n+1) → ℝ} (h : w ≤ v) :
    widthChart w ⊆ widthChart v := by
  rintro x ⟨hx,hx'⟩
  exact ⟨fun i => (hx i).trans (h i.castSucc),hx'.trans (h (Fin.last n))⟩

theorem widthChart_volume_ne_top {n : ℕ} (w : Fin (n+1) → ℝ) :
    volume (widthChart w) ≠ ∞ := by
  have hsub : widthChart w ⊆ Set.Icc (fun i => -w i.castSucc) (fun i => w i.castSucc) := by
    rintro x ⟨hx,_⟩
    exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩
  apply ne_of_lt
  refine (measure_mono hsub).trans_lt ?_
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

theorem chartBoxSlice_volume_zero_of_width_zero {m : ℕ} (w : Fin m → ℝ)
    {a b : ℝ} (h : a=0 ∨ b=0) : volume (chartBoxSlice w a b) = 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (chartBoxSlice_closed w a b).measurableSet]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro z
  dsimp only [Pi.zero_apply]
  by_cases hz : ∀ i, |z i| ≤ w i
  · have he : Prod.mk z ⁻¹' chartBoxSlice w a b = boxFiber a b (-∑ i,z i) := by
      ext y
      change ((∀ i, |z i| ≤ w i) ∧ y ∈ boxFiber a b (-∑ i,z i)) ↔ _
      exact and_iff_right hz
    rw [he,volume_boxFiber]
    apply ENNReal.ofReal_eq_zero.mpr
    apply (min_le_left _ _).trans
    rcases h with ha|hb
    · linarith [min_le_left a b]
    · linarith [min_le_right a b]
  · have he : Prod.mk z ⁻¹' chartBoxSlice w a b = ∅ := by
      ext y
      change ((∀ i, |z i| ≤ w i) ∧ y ∈ boxFiber a b (-∑ i,z i)) ↔ False
      exact ⟨fun h' => hz h'.1, False.elim⟩
    rw [he,measure_empty]

theorem widthChart_volume_zero_of_width_zero {m : ℕ} (w : Fin (m+2) → ℝ)
    (j : Fin (m+2)) (h : w j=0) : volume (widthChart w)=0 := by
  revert h
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro h
    rw [widthChart_volume_eq w (0 : Fin (m+1))]
    exact chartBoxSlice_volume_zero_of_width_zero _ (Or.inr h)
  · intro h
    rw [widthChart_volume_eq w i]
    exact chartBoxSlice_volume_zero_of_width_zero _ (Or.inl h)

theorem widthChart_volume_one_pos (n : ℕ) :
    0 < volume (widthChart (fun _ : Fin (n+1) => 1)) := by
  let d : ℝ := 1/((n:ℝ)+1)
  have hd : 0 < d := by positivity
  have hdm : (n:ℝ)*d ≤ 1 := by
    have h : d*((n:ℝ)+1)=1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd1 : d ≤ 1 := by
    have h : d*((n:ℝ)+1)=1 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h,mul_nonneg (show (0:ℝ) ≤ n by positivity) hd.le]
  have hsub : Set.Icc (fun _ : Fin n => -d) (fun _ => d) ⊆
      widthChart (fun _ : Fin (n+1) => 1) := by
    intro z hz
    have hb (i : Fin n) : |z i| ≤ d := abs_le.mpr ⟨hz.1 i,hz.2 i⟩
    refine ⟨fun i => (hb i).trans hd1,?_⟩
    calc
      |∑ i,z i| ≤ ∑ i, |z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n:ℝ)*d := by
        simpa [Finset.sum_const] using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i)
      _ ≤ 1 := hdm
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Icc_pi,pos_iff_ne_zero,Finset.prod_ne_zero_iff]
  intro i _
  rw [←pos_iff_ne_zero,ENNReal.ofReal_pos]
  linarith

noncomputable def bump {n : ℕ} (w : Fin (n+1) → ℝ) (k : ℕ) :
    Fin (n+1) → ℝ := fun i => w i + 1/((k:ℝ)+1)

lemma widthChart_iInter_bump {n : ℕ} (w : Fin (n+1) → ℝ) :
    (⋂ k : ℕ, widthChart (bump w k)) = widthChart w := by
  ext z
  constructor
  · intro h
    have step (a b : ℝ) (hh : ∀ k : ℕ, a ≤ b+1/((k:ℝ)+1)) : a ≤ b := by
      by_contra! hab
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
      linarith [hh k]
    have hz (k : ℕ) : z ∈ widthChart (bump w k) := Set.mem_iInter.mp h k
    exact ⟨fun i => step _ _ (fun k => (hz k).1 i), step _ _ (fun k => (hz k).2)⟩
  · intro h
    apply Set.mem_iInter.mpr
    intro k
    exact widthChart_mono (fun i => by simp only [bump]; exact le_add_of_nonneg_right (by positivity)) h

theorem widthChart_volume_usc (n : ℕ) :
    UpperSemicontinuous (fun w : Fin (n+1) → ℝ => volume (widthChart w)) := by
  intro w y hy
  have hant : Antitone (fun k : ℕ => widthChart (bump w k)) := by
    intro i j hij
    apply widthChart_mono
    intro k
    simpa only [bump] using add_le_add_right
      (one_div_le_one_div_of_le (by positivity : (0:ℝ)<(i:ℝ)+1)
        (by exact_mod_cast Nat.succ_le_succ hij : (i:ℝ)+1 ≤ (j:ℝ)+1)) (w k)
  have heq : volume (widthChart w) = ⨅ k : ℕ, volume (widthChart (bump w k)) := by
    rw [←widthChart_iInter_bump w]
    exact hant.measure_iInter (fun k => (widthChart_closed _).measurableSet.nullMeasurableSet)
      ⟨0,widthChart_volume_ne_top _⟩
  change volume (widthChart w) < y at hy
  rw [heq,iInf_lt_iff] at hy
  obtain ⟨k,hk⟩ := hy
  have hOpen : IsOpen {v : Fin (n+1) → ℝ | ∀ i, v i < bump w k i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hm : w ∈ {v : Fin (n+1) → ℝ | ∀ i, v i < bump w k i} := by
    intro i
    simp only [bump]
    have hd : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    linarith
  exact Filter.mem_of_superset (hOpen.mem_nhds hm) (fun v hv =>
    (measure_mono (widthChart_mono fun i => (hv i).le)).trans_lt hk)

theorem widthChart_maximized_uniquely_at_one {m : ℕ}
    (w : Fin (m+2) → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = (m:ℝ)+2) :
    volume (widthChart w) ≤ volume (widthChart (1 : Fin (m+2) → ℝ)) ∧
      (volume (widthChart w) = volume (widthChart (1 : Fin (m+2) → ℝ)) → w = 1) := by
  let S : Set (Fin (m+2) → ℝ) :=
    {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j = (m:ℝ)+2}
  have h1 : (1 : Fin (m+2) → ℝ) ∈ S := by
    change (∀ _, 0 ≤ (1:ℝ)) ∧ (∑ _ : Fin (m+2), (1:ℝ)) = (m:ℝ)+2
    simp [Finset.sum_const]
  have hC : IsCompact S := by
    have hEq : S = Set.Icc 0 (fun _ => (m:ℝ)+2) ∩
        {v : Fin (m+2) → ℝ | ∑ j, v j = (m:ℝ)+2} := by
      ext v
      constructor
      · rintro ⟨hv,ht⟩
        refine ⟨⟨hv,fun j => ?_⟩,ht⟩
        rw [←ht]
        exact Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ j)
      · rintro ⟨⟨hv,_⟩,ht⟩
        exact ⟨hv,ht⟩
    rw [hEq]
    exact isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  obtain ⟨v,hv,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨1,h1⟩ hC
    ( (widthChart_volume_usc (m+1)).upperSemicontinuousOn S)
  have hpos (t : Fin (m+2) → ℝ) (ht : t ∈ S)
      (hh : volume (widthChart (1 : Fin (m+2) → ℝ)) ≤ volume (widthChart t)) (j : Fin (m+2)) : 0 < t j := by
    rcases (ht.1 j).eq_or_lt with e|h
    · have hz := widthChart_volume_zero_of_width_zero t j e.symm
      exact ((widthChart_volume_one_pos (m+1)).not_ge (hh.trans_eq hz)).elim
    · exact h
  have hv1 : v = 1 :=
    positive_maximizing_widths_eq_one v (hpos v hv (hmax h1)) hv.2
      (fun u hu hu' => hmax (show u ∈ S from ⟨fun j => (hu j).le,hu'⟩))
  subst v
  have hww : w ∈ S := ⟨hw,hs⟩
  refine ⟨hmax hww,fun he => ?_⟩
  exact positive_maximizing_widths_eq_one w (hpos w hww he.ge) hs
    (fun u hu hu' => (hmax (show u ∈ S from ⟨fun j => (hu j).le,hu'⟩)).trans_eq he.symm)

theorem centeredAt_chart_eq {n : ℕ} (c : Fin (n+1) → ℝ) (hc : ∑ j,c j = 0) :
    (@liftCore n) ⁻¹' centeredAt n c = widthChart (fun j => 1-c j) := by
  ext z
  change liftCore z ∈ centeredAt n c ↔ z ∈ widthChart (fun j => 1-c j)
  rw [centeredAt_iff hc]
  have hs : ∑ j, liftCore z j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [liftCore]
  simp only [hs,true_and]
  change (∀ j, |liftCore z j| ≤ 1-c j) ↔
    ((∀ j, |z j| ≤ 1-c j.castSucc) ∧ |∑ j,z j| ≤ 1-c (Fin.last n))
  constructor
  · intro h
    exact ⟨fun j => by simpa only [liftCore,Fin.snoc_castSucc] using h j.castSucc,
      by simpa only [liftCore,Fin.snoc_last,abs_neg] using h (Fin.last n)⟩
  · rintro ⟨h,h'⟩ j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [liftCore,Fin.snoc_last,abs_neg] using h'
    · simpa only [liftCore,Fin.snoc_castSucc] using h k

theorem centeredAt_unique_chart_max {m : ℕ} (c : Fin (m+2) → ℝ)
    (hc : c ∈ simplexSection (m+1)) :
    volume ((@liftCore (m+1)) ⁻¹' centeredAt (m+1) c) ≤
      volume ((@liftCore (m+1)) ⁻¹' centeredAt (m+1) 0) ∧
      (volume ((@liftCore (m+1)) ⁻¹' centeredAt (m+1) c) =
        volume ((@liftCore (m+1)) ⁻¹' centeredAt (m+1) 0) → c=0) := by
  have hs : ∑ j, c j = 0 := hc.1
  have hle : ∀ j, c j ≤ 1 := hc.2
  have hw : ∀ j, 0 ≤ 1-c j := fun j => sub_nonneg.mpr (hle j)
  have ht : ∑ j, (1-c j) = (m:ℝ)+2 := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, hs]
  have h := widthChart_maximized_uniquely_at_one (fun j => 1-c j) hw ht
  rw [centeredAt_chart_eq c hs, centeredAt_chart_eq 0 (by simp)]
  have hzero : (fun j : Fin (m+2) => 1-(0 : Fin (m+2) → ℝ) j) = 1 := by
    funext j
    simp
  rw [hzero]
  refine ⟨h.1,fun he => ?_⟩
  have hf := h.2 he
  funext j
  have hj := congrFun hf j
  change 1-c j=1 at hj
  change c j=0
  linarith

#print axioms centeredAt_unique_chart_max
#print axioms widthChart_maximized_uniquely_at_one
#print axioms widthChart_volume_usc
#print axioms widthChart_volume_zero_of_width_zero
#print axioms widthChart_volume_one_pos
end OSP.Brannen
