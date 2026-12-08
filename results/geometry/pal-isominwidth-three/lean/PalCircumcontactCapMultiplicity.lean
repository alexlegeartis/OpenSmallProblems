import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
namespace OSP.PalCircumcontact
open Set MeasureTheory
open scoped ENNReal
noncomputable section
open Classical

theorem three_caps {α : Type*} [MeasurableSpace α] (μ : Measure α) {A B C J : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (hJ : MeasurableSet J)
    (hAJ : A∩B∩C ⊆ J) :
    μ A+μ B+μ C ≤ 3*μ (A∪B∪C) ∧
    μ A+μ B+μ C ≤ 2*μ (A∪B∪C)+μ J := by
  let U := A∪B∪C
  have hU : MeasurableSet U := (hA.union hB).union hC
  let one : α → ℝ≥0∞ := fun _ => 1
  let two : α → ℝ≥0∞ := fun _ => 2
  let three : α → ℝ≥0∞ := fun _ => 3
  have H : Measurable (A.indicator one + B.indicator one) :=
    (measurable_const.indicator hA).add (measurable_const.indicator hB)
  have hf (x : α) :
      A.indicator one x+B.indicator one x+C.indicator one x ≤ U.indicator three x ∧
      A.indicator one x+B.indicator one x+C.indicator one x ≤ U.indicator two x+J.indicator one x := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hc : x ∈ C
    all_goals
      have hj : x∈A → x∈B → x∈C → x∈J := fun h₁ h₂ h₃ => hAJ ⟨⟨h₁,h₂⟩,h₃⟩
      by_cases hJx : x ∈ J
      all_goals simp_all [U,one,two,three,Set.indicator] <;> norm_num
  have hL := lintegral_mono (μ := μ) (fun x => (hf x).1)
  have hR := lintegral_mono (μ := μ) (fun x => (hf x).2)
  change (∫⁻ x, ((A.indicator one+B.indicator one)+C.indicator one) x ∂μ) ≤ _ at hL hR
  change _ ≤ (∫⁻ x, (U.indicator two+J.indicator one) x ∂μ) at hR
  have he : (∫⁻ x, A.indicator one x+B.indicator one x+C.indicator one x ∂μ) = μ A+μ B+μ C := by
    change (∫⁻ x, (A.indicator one+B.indicator one) x+C.indicator one x ∂μ) = _
    rw [lintegral_add_left H]
    change ((∫⁻ x, A.indicator one x+B.indicator one x ∂μ)+(∫⁻ x,C.indicator one x ∂μ)) = _
    rw [lintegral_add_left (measurable_const.indicator hA)]
    simp [one,lintegral_indicator_const,hA,hB,hC]
  simp only [Pi.add_apply] at hL hR
  rw [he] at hL hR
  rw [lintegral_add_left (measurable_const.indicator hU)] at hR
  simp only [one,two,three,lintegral_indicator_const hA,lintegral_indicator_const hB,
    lintegral_indicator_const hC,lintegral_indicator_const hU,lintegral_indicator_const hJ,one_mul] at hL hR
  exact ⟨hL,hR⟩

#print axioms three_caps
end
end OSP.PalCircumcontact
