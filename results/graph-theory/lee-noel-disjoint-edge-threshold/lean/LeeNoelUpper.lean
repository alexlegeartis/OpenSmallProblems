import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import LeeNoelGraphon
import LeeNoelNumeric
namespace OSP.LeeNoel
noncomputable section
open Set MeasureTheory
open scoped ENNReal

def wp : ℝ := (1+upperX)/2
def wq : ℝ := (1-upperX)/2
def wmid : ℝ := wq+wp/2
def stepLabel (x : ℝ) : Fin 3 := if x<wq then 0 else if x<wmid then 1 else 2
def stepWeight (i : Fin 3) : ℝ := if i.val=0 then wq else wp/2
def stepK (i j : Fin 3) : ℝ :=
  if i.val=j.val then 0 else if i.val=0 ∨ j.val=0 then 1 else 2*upperX/wp

theorem label_measurable : Measurable stepLabel := by
  unfold stepLabel
  apply Measurable.ite (measurableSet_Iio)
  · exact measurable_const
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const

def stepGraphon : Graphon where
  w := fun z => stepK (stepLabel z.1) (stepLabel z.2)
  measurable := (measurable_of_finite (fun z : Fin 3 × Fin 3 => stepK z.1 z.2)).comp
    ((label_measurable.comp measurable_fst).prodMk (label_measurable.comp measurable_snd))
  symmetric x y := by
    change stepK (stepLabel x) (stepLabel y) = stepK (stepLabel y) (stepLabel x)
    by_cases h : (stepLabel x).val = (stepLabel y).val
    · simp [stepK,h]
    · simp [stepK,h,Ne.symm h,or_comm]
  bounds z := by
    unfold stepK
    split <;> try norm_num
    split <;> norm_num [upperX,wp]

def weightMeasure : Measure (Fin 3) := Measure.map stepLabel unitMeasure
instance : IsProbabilityMeasure weightMeasure := Measure.isProbabilityMeasure_map label_measurable.aemeasurable

private theorem label_zero (x : ℝ) : stepLabel x = 0 ↔ x < wq := by
  unfold stepLabel
  by_cases h : x<wq
  · simp [h]
  · by_cases h' : x<wmid <;> simp [h,h']

private theorem label_one (x : ℝ) : stepLabel x = 1 ↔ wq ≤ x ∧ x < wmid := by
  unfold stepLabel
  by_cases h : x<wq
  · simp [h,not_le.mpr h]
  · by_cases h' : x<wmid <;> simp [h,h',le_of_not_gt h]

private theorem label_two (x : ℝ) : stepLabel x = 2 ↔ wmid ≤ x := by
  have hw : wq ≤ wmid := by norm_num [wmid,wq,wp,upperX]
  unfold stepLabel
  by_cases h : x<wq
  · simp [h,not_le.mpr (h.trans_le hw)]
  · by_cases h' : x<wmid
    · simp [h,h',not_le.mpr h']
    · simp [h,h',le_of_not_gt h']

theorem label_mass (i : Fin 3) : weightMeasure {i} = ENNReal.ofReal (stepWeight i) := by
  rw [weightMeasure, Measure.map_apply label_measurable (measurableSet_singleton i),
    unitMeasure, Measure.restrict_apply (label_measurable (measurableSet_singleton i))]
  fin_cases i
  · change volume (stepLabel ⁻¹' ({0}:Set (Fin 3)) ∩ Icc 0 1) = ENNReal.ofReal (stepWeight 0)
    have h : stepLabel ⁻¹' ({0} : Set (Fin 3)) ∩ Icc (0:ℝ) 1 = Ico 0 wq := by
      ext x
      have h1 : wq ≤ 1 := by norm_num [wq,upperX]
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,label_zero,mem_Icc,mem_Ico]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans h1⟩⟩
    rw [h,Real.volume_Ico]
    simp [stepWeight]
  · change volume (stepLabel ⁻¹' ({1}:Set (Fin 3)) ∩ Icc 0 1) = ENNReal.ofReal (stepWeight 1)
    have h : stepLabel ⁻¹' ({1} : Set (Fin 3)) ∩ Icc (0:ℝ) 1 = Ico wq wmid := by
      ext x
      have h0 : 0 ≤ wq := by norm_num [wq,upperX]
      have h1 : wmid ≤ 1 := by norm_num [wmid,wq,wp,upperX]
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,label_one,mem_Icc,mem_Ico]
      constructor
      · intro h
        exact ⟨h.1.1,h.1.2⟩
      · intro h
        exact ⟨⟨h.1,h.2⟩,⟨h0.trans h.1,h.2.le.trans h1⟩⟩
    rw [h,Real.volume_Ico]
    norm_num [stepWeight,wmid,wq,wp,upperX]
  · change volume (stepLabel ⁻¹' ({2}:Set (Fin 3)) ∩ Icc 0 1) = ENNReal.ofReal (stepWeight 2)
    have h : stepLabel ⁻¹' ({2} : Set (Fin 3)) ∩ Icc (0:ℝ) 1 = Icc wmid 1 := by
      ext x
      have h0 : 0 ≤ wmid := by norm_num [wmid,wq,wp,upperX]
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,label_two,mem_Icc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h0.trans h.1,h.2⟩⟩
    rw [h,Real.volume_Icc]
    norm_num [stepWeight,wmid,wq,wp,upperX]

theorem weightMeasure_real (i : Fin 3) : weightMeasure.real {i} = stepWeight i := by
  unfold Measure.real
  rw [label_mass,ENNReal.toReal_ofReal]
  fin_cases i <;> norm_num [stepWeight,wq,wp,upperX]

abbrev LabelTriple := Fin 3 × (Fin 3 × Fin 3)
def labels : Triple → LabelTriple := Prod.map stepLabel (Prod.map stepLabel stepLabel)
def labelCube : Measure LabelTriple := weightMeasure.prod (weightMeasure.prod weightMeasure)
instance : IsProbabilityMeasure labelCube := by unfold labelCube; infer_instance

theorem labels_preserving : MeasurePreserving labels cubeMeasure labelCube := by
  have h : MeasurePreserving stepLabel unitMeasure weightMeasure := ⟨label_measurable,rfl⟩
  exact h.prod (h.prod h)

theorem labelCube_real (z : LabelTriple) :
    labelCube.real {z} = stepWeight z.1 * (stepWeight z.2.1*stepWeight z.2.2) := by
  rcases z with ⟨i,j,k⟩
  have h1 : ({(i,j,k)} : Set LabelTriple) = {i} ×ˢ ({j} ×ˢ {k}) := by ext z; simp [Prod.ext_iff, and_assoc]
  rw [h1,labelCube,measureReal_prod_prod,measureReal_prod_prod,
    weightMeasure_real,weightMeasure_real,weightMeasure_real]

theorem finite_expectation (f : LabelTriple → ℝ) :
    (∫ z, f (labels z) ∂cubeMeasure) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        stepWeight i*(stepWeight j*stepWeight k)*f (i,j,k) := by
  have hf : Measurable f := measurable_of_finite _
  have he : (∫ z, f (labels z) ∂cubeMeasure) = ∫ z, f z ∂labelCube := by
    rw [← labels_preserving.map_eq]
    exact (integral_map labels_preserving.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hi : Integrable f labelCube := Integrable.of_bound hf.aestronglyMeasurable (∑ x, ‖f x‖)
    (Filter.Eventually.of_forall fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x))
  rw [he,integral_fintype hi,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,labelCube_real,smul_eq_mul]

theorem step_p : e stepGraphon = wp := by
  change (∫ z, (fun c : LabelTriple => stepK c.1 c.2.1) (labels z) ∂cubeMeasure) = _
  rw [finite_expectation (fun c : LabelTriple => stepK c.1 c.2.1)]
  norm_num [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,Fin.val_natCast,stepWeight,stepK,wp,wq,upperX]

theorem step_A : A (profile stepGraphon) = upperA := by
  change 8*(∫ z, (fun c : LabelTriple => stepK c.1 c.2.1*stepK c.2.1 c.2.2*
    stepK c.2.2 c.1) (labels z) ∂cubeMeasure) = _
  rw [finite_expectation (fun c : LabelTriple => stepK c.1 c.2.1*stepK c.2.1 c.2.2*stepK c.2.2 c.1)]
  norm_num [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,Fin.val_natCast,stepWeight,stepK,wp,wq,upperX,upperA]

theorem step_B : B (profile stepGraphon) = upperB := by
  change 8*(∫ z, (fun c : LabelTriple => (1-stepK c.1 c.2.1)*(1-stepK c.2.1 c.2.2)*
    (1-stepK c.2.2 c.1)) (labels z) ∂cubeMeasure) = _
  rw [finite_expectation (fun c : LabelTriple => (1-stepK c.1 c.2.1)*(1-stepK c.2.1 c.2.2)*(1-stepK c.2.2 c.1))]
  norm_num [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,Fin.val_natCast,stepWeight,stepK,wp,wq,upperX,upperB,upperA]

theorem step_x : (profile stepGraphon).x = upperX := by
  unfold profile
  rw [step_p]
  unfold wp
  ring

theorem upper_graphon :
    (profile stepGraphon).x ∈ Icc (1/10:ℝ) (1/3) ∧
    strict (profile stepGraphon).x (A (profile stepGraphon)) (B (profile stepGraphon)) upperRate := by
  rw [step_x,step_A,step_B]
  exact ⟨⟨by norm_num [upperX],by norm_num [upperX]⟩,upper_exact⟩

#print axioms upper_graphon
end
end OSP.LeeNoel
