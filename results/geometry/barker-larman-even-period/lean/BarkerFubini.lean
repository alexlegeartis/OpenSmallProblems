import BarkerGaps
import Mathlib.MeasureTheory.Integral.Prod

open Set Function MeasureTheory
open scoped MeasureTheory
namespace OSP.Barker

/-- Geometric layer: between two increasing graphs, horizontal sections are the
intervals between their inverses.  No differentiability of the graphs enters. -/
theorem weighted_strip_swap (F G : ℝ ≃o ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (a b : ℝ) (ha : F a = G a) (hb : F b = G b) :
    (∫ x in Ioo a b, ∫ y in Ioo (min (F x) (G x)) (max (F x) (G x)), w (y-x)) =
      (∫ y in Ioo (F a) (F b),
        ∫ x in Ioo (min (F.symm y) (G.symm y)) (max (F.symm y) (G.symm y)), w (y-x)) := by
  let S : Set (ℝ×ℝ) := {p | p.1 ∈ Ioo a b ∧
    p.2 ∈ Ioo (min (F p.1) (G p.1)) (max (F p.1) (G p.1))}
  let H : ℝ×ℝ → ℝ := fun p => w (p.2-p.1)
  have hH : Continuous H := hw.comp (continuous_snd.sub continuous_fst)
  have hS : MeasurableSet S := by
    apply IsOpen.measurableSet
    apply IsOpen.inter (isOpen_Ioo.preimage continuous_fst)
    apply IsOpen.inter
    · exact isOpen_lt ((F.continuous.comp continuous_fst).min
          (G.continuous.comp continuous_fst)) continuous_snd
    · exact isOpen_lt continuous_snd ((F.continuous.comp continuous_fst).max
          (G.continuous.comp continuous_fst))
  have hSsub : S ⊆ Icc a b ×ˢ Icc (F a) (F b) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have ha' := F.monotone hx.1.le
    have ha'' := G.monotone hx.1.le
    have hb' := F.monotone hx.2.le
    have hb'' := G.monotone hx.2.le
    rw [← ha] at ha''
    rw [← hb] at hb''
    exact ⟨⟨hx.1.le,hx.2.le⟩,(le_min ha' ha'').trans hy.1.le,hy.2.le.trans (max_le hb' hb'')⟩
  have hI : Integrable (S.indicator H) (volume.prod volume) :=
    (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSsub |>.integrable_indicator hS
  have vs (x : ℝ) : Prod.mk x ⁻¹' S =
      if x ∈ Ioo a b then Ioo (min (F x) (G x)) (max (F x) (G x)) else ∅ := by
    ext y
    change (x ∈ Ioo a b ∧ _) ↔ _
    by_cases hx : x ∈ Ioo a b <;> simp only [hx, if_true, if_false, true_and, false_and, mem_empty_iff_false]
  have hs (y : ℝ) : (fun x : ℝ => (x,y)) ⁻¹' S =
      if y ∈ Ioo (F a) (F b) then
        Ioo (min (F.symm y) (G.symm y)) (max (F.symm y) (G.symm y)) else ∅ := by
    ext x
    have eqsec : y ∈ Ioo (min (F x) (G x)) (max (F x) (G x)) ↔
        x ∈ Ioo (min (F.symm y) (G.symm y)) (max (F.symm y) (G.symm y)) := by
      simp only [mem_Ioo,min_lt_iff,lt_max_iff]
      have h1 : F x < y ↔ x < F.symm y := by
        simpa only [F.apply_symm_apply] using (F.lt_iff_lt (x := x) (y := F.symm y))
      have h2 : G x < y ↔ x < G.symm y := by
        simpa only [G.apply_symm_apply] using (G.lt_iff_lt (x := x) (y := G.symm y))
      have h3 : y < F x ↔ F.symm y < x := by
        simpa only [F.apply_symm_apply] using (F.lt_iff_lt (x := F.symm y) (y := x))
      have h4 : y < G x ↔ G.symm y < x := by
        simpa only [G.apply_symm_apply] using (G.lt_iff_lt (x := G.symm y) (y := x))
      rw [h1,h2,h3,h4]
      tauto
    change (x ∈ Ioo a b ∧ _) ↔ _
    by_cases hy : y ∈ Ioo (F a) (F b)
    · rw [if_pos hy, eqsec]
      refine ⟨And.right, fun hx => ⟨?_,hx⟩⟩
      have f1 : a < F.symm y := F.lt_iff_lt.mp (by simpa using hy.1)
      have f2 : F.symm y < b := F.lt_iff_lt.mp (by simpa using hy.2)
      have g1 : a < G.symm y := G.lt_iff_lt.mp (by simpa [← ha] using hy.1)
      have g2 : G.symm y < b := G.lt_iff_lt.mp (by simpa [← hb] using hy.2)
      exact ⟨(lt_min f1 g1).trans hx.1,hx.2.trans (max_lt f2 g2)⟩
    · rw [if_neg hy]
      constructor
      · rintro ⟨hx,hxy⟩
        have f1 := F.strictMono hx.1
        have f2 := F.strictMono hx.2
        have g1 := G.strictMono hx.1
        have g2 := G.strictMono hx.2
        rw [← ha] at g1
        rw [← hb] at g2
        exact (hy ⟨(lt_min f1 g1).trans hxy.1,hxy.2.trans (max_lt f2 g2)⟩).elim
      · simp
  have line1 (x : ℝ) : (∫ y, S.indicator H (x,y)) =
      (Ioo a b).indicator (fun x => ∫ y in Ioo (min (F x) (G x)) (max (F x) (G x)), w (y-x)) x := by
    rw [show (fun y => S.indicator H (x,y)) =
        (Prod.mk x ⁻¹' S).indicator (fun y => w (y-x)) by rfl]
    rw [integral_indicator (hS.preimage (by fun_prop)),vs]
    by_cases h : x ∈ Ioo a b <;> simp [h]
  have line2 (y : ℝ) : (∫ x, S.indicator H (x,y)) =
      (Ioo (F a) (F b)).indicator (fun y =>
        ∫ x in Ioo (min (F.symm y) (G.symm y)) (max (F.symm y) (G.symm y)), w (y-x)) y := by
    rw [show (fun x => S.indicator H (x,y)) =
        ((fun x : ℝ => (x,y)) ⁻¹' S).indicator (fun x => w (y-x)) by rfl]
    rw [integral_indicator (hS.preimage (by fun_prop)),hs]
    by_cases h : y ∈ Ioo (F a) (F b) <;> simp [h]
  have sw := integral_integral_swap (f := fun x y : ℝ => S.indicator H (x,y)) hI
  simp_rw [line1,line2,integral_indicator measurableSet_Ioo] at sw
  exact sw

#print axioms weighted_strip_swap
end OSP.Barker
