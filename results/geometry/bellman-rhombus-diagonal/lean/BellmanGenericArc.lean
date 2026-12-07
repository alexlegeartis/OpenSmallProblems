import Mathlib.Analysis.ConstantSpeed
open Set

theorem interval_trace_reparam_public {E : Type*} [MetricSpace E]
    (f : ℝ → E) (hf : ContinuousOn f (Icc 0 1))
    (hb : BoundedVariationOn f (Icc 0 1)) :
    ∃ g : ℝ → E, let L := (eVariationOn f (Icc 0 1)).toReal
      (∀ ⦃a b : ℝ⦄, a ∈ Icc 0 L → b ∈ Icc 0 L → a ≤ b →
        edist (g a) (g b) ≤ ENNReal.ofReal (b - a)) ∧
      g '' Icc 0 L = f '' Icc 0 1 := by
  let S : Set ℝ := Icc 0 1
  let v := variationOnFromTo f S 0
  let g := naturalParameterization f S 0
  let L := (eVariationOn f S).toReal
  have hz : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
  have hloc := hb.locallyBoundedVariationOn
  have hc : ContinuousOn v S := by
    intro x hx
    have hleft : ContinuousWithinAt v (S ∩ Iio x) x := by
      have hf' := (hf x hx).mono (inter_subset_left : S ∩ Iio x ⊆ S)
      simpa only [ContinuousWithinAt, v, dist_self, sub_zero] using variationOnFromTo.tendsto_left hz hx hloc hf'
    have hright : ContinuousWithinAt v (S ∩ Ioi x) x := by
      have hf' := (hf x hx).mono (inter_subset_left : S ∩ Ioi x ⊆ S)
      simpa only [ContinuousWithinAt, v, dist_self, add_zero] using variationOnFromTo.tendsto_right hz hx hloc hf'
    have hu : S = insert x ((S ∩ Iio x) ∪ (S ∩ Ioi x)) := by
      ext y
      simp only [mem_insert_iff, mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
      constructor
      · intro hy
        rcases lt_trichotomy y x with h | h | h
        · exact Or.inr (Or.inl ⟨hy,h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨hy,h⟩)
      · rintro (rfl | ⟨hy,_⟩ | ⟨hy,_⟩)
        · exact hx
        · exact hy
        · exact hy
    rw [hu]
    exact (hleft.union hright).insert
  have hm : MonotoneOn v S := variationOnFromTo.monotoneOn hloc hz
  have hv0 : v 0 = 0 := by
    change variationOnFromTo f S 0 0 = 0
    have he : S ∩ ({0} : Set ℝ) = {0} := inter_eq_right.mpr (singleton_subset_iff.mpr hz)
    simp [variationOnFromTo, Set.Icc_self, he]
  have hv1 : v 1 = L := by
    change variationOnFromTo f S 0 1 = (eVariationOn f S).toReal
    simp [variationOnFromTo, S]
  have hr : v '' S = Icc 0 L := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hv0 ▸ hm hz hx hx.1, hv1 ▸ hm hx ho hx.2⟩
    · simpa only [hv0, hv1] using intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc
  refine ⟨g, ?_, ?_⟩
  · intro a b ha hb' hab
    have ha' : a ∈ v '' S := hr ▸ ha
    have hb'' : b ∈ v '' S := hr ▸ hb'
    have hspeed := has_unit_speed_naturalParameterization f hloc hz
    have hbound := hspeed ha' hb''
    calc
      edist (g a) (g b) ≤ eVariationOn g ((v '' S) ∩ Icc a b) :=
        eVariationOn.edist_le g ⟨ha', le_rfl, hab⟩ ⟨hb'', hab, le_rfl⟩
      _ = ENNReal.ofReal (b-a) := by simpa only [NNReal.coe_one, one_mul] using hbound
  · change g '' Icc 0 L = f '' S
    rw [← hr]
    calc
      g '' (v '' S) = (g ∘ v) '' S := Set.image_image g v S
      _ = f '' S := Set.EqOn.image_eq (fun x hx =>
        edist_eq_zero.mp (edist_naturalParameterization_eq_zero hloc hz hx))

#print axioms interval_trace_reparam_public
