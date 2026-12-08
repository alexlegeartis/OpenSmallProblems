import PalCircumcontactGeometry
import PalCircumcontactCapMultiplicity
namespace OSP.PalCircumcontact
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem three_caps_real {K A B C : Set Space} (hK : IsCompact K)
    (haK : A⊆K) (hbK : B⊆K) (hcK : C⊆K)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    volume3 A+volume3 B+volume3 C≤3*volume3 (A∪B∪C) ∧
    volume3 A+volume3 B+volume3 C≤2*volume3 (A∪B∪C)+volume3 (A∩B∩C) := by
  let J := A∩B∩C
  let U := A∪B∪C
  have hJ := (ha.inter hb).inter hc
  have haM : volume A≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono haK)
  have hbM : volume B≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hbK)
  have hcM : volume C≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hcK)
  have huM : volume U≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (union_subset (union_subset haK hbK) hcK))
  have hjM : volume J≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (fun _ h => haK h.1.1))
  obtain ⟨h1,h2⟩ := three_caps volume ha hb hc hJ (subset_refl J)
  have hf1 : 3*volume U ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) huM
  have hf2 : 2*volume U+volume J ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) huM,hjM⟩
  have H1 := ENNReal.toReal_mono hf1 h1
  have H2 := ENNReal.toReal_mono hf2 h2
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨haM,hbM⟩) hcM,ENNReal.toReal_add haM hbM,ENNReal.toReal_mul] at H1
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨haM,hbM⟩) hcM,ENNReal.toReal_add haM hbM,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) huM) hjM,ENNReal.toReal_mul] at H2
  exact ⟨by simpa [volume3] using H1,by simpa [volume3] using H2⟩

theorem two_disjoint_real_volume {K A B : Set Space} (hK : IsCompact K)
    (haK : A⊆K) (hbK : B⊆K) (hb : MeasurableSet B) (hD : Disjoint A B) :
    volume3 A+volume3 B≤volume3 K := by
  have haM : volume A≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono haK)
  have hbM : volume B≠⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hbK)
  have h := ENNReal.toReal_mono hK.measure_lt_top.ne (measure_mono (μ:=volume) (union_subset haK hbK))
  rw [measure_union hD hb,ENNReal.toReal_add haM hbM] at h
  exact h

#print axioms three_caps_real
#print axioms two_disjoint_real_volume
end
end OSP.PalCircumcontact
