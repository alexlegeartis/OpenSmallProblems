import BrannenAttain
import BrannenArithmetic

open MeasureTheory
open scoped ENNReal

namespace OSP.Brannen

def clippedCube (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ coordinateCube n ∧ ∑ i, x i ≤ t}

def cubeSlab (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ coordinateCube n ∧ a ≤ ∑ i, x i ∧ ∑ i, x i ≤ b}

lemma coordinateCube_eq (n : ℕ) :
    coordinateCube n = Set.Icc (fun _ => -1) (fun _ => 1) := by
  ext x
  exact ⟨fun h => ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩,
    fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩⟩

lemma volume_finite_of_subset_coordinateCube {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : s ⊆ coordinateCube n) : volume s ≠ ∞ := by
  apply ne_of_lt
  refine (measure_mono hs).trans_lt ?_
  rw [coordinateCube_eq, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

lemma clippedCube_closed (n : ℕ) (t : ℝ) : IsClosed (clippedCube n t) := by
  rw [clippedCube,Set.ofPred_and,coordinateCube_eq]
  exact isClosed_Icc.inter (isClosed_le (continuous_finsetSum _ fun i _ =>
    continuous_apply i) continuous_const)

lemma sumLevel_volume_zero (n : ℕ) (t : ℝ) :
    volume {x : Fin (n+1) → ℝ | ∑ i, x i = t} = 0 := by
  let i : Fin (n+1) := Fin.last n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ j, p.2 j = t}
  have hm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ i
  have hpre : e ⁻¹' S = {x : Fin (n+1) → ℝ | ∑ j,x j=t} := by
    ext x
    change (x i+∑ j, x (i.succAbove j)=t) ↔ (∑ j, x j)=t
    rw [Fin.sum_univ_succAbove x i]
  have hS : MeasurableSet S := (isClosed_eq (continuous_fst.add
    (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd))
    continuous_const).measurableSet
  rw [←hpre,←Measure.map_apply hm.measurable hS,hm.map_eq,Measure.volume_eq_prod,
    Measure.prod_apply_symm hS]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro z
  dsimp only [Pi.zero_apply]
  have he : (fun x => (x,z)) ⁻¹' S = {t-∑ j,z j} := by
    ext x
    change (x+∑ j,z j=t) ↔ x=t-∑ j,z j
    exact ⟨fun h => by linarith,fun h => by linarith⟩
  rw [he,measure_singleton]

lemma cubeSlab_volume_formula (n : ℕ) {a b : ℝ} (hab : a≤b) :
    (volume (cubeSlab (n+1) a b)).toReal =
      (volume (clippedCube (n+1) b)).toReal - (volume (clippedCube (n+1) a)).toReal := by
  let A := clippedCube (n+1) a
  let B := clippedCube (n+1) b
  let T := {x : Fin (n+1) → ℝ | x ∈ coordinateCube (n+1) ∧ a < ∑ i,x i ∧ ∑ i,x i ≤ b}
  let U := cubeSlab (n+1) a b
  have hd : Disjoint A T := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_,h⟩ ⟨_,h',_⟩
    exact h'.not_ge h
  have hT : MeasurableSet T := by
    have he : T=B\A := by
      ext x
      change (_ ∧ a < ∑ i,x i ∧ ∑ i,x i ≤ b) ↔
        ((_ ∧ ∑ i,x i ≤ b) ∧ ¬(_ ∧ ∑ i,x i ≤ a))
      constructor
      · rintro ⟨hx,ha,hb⟩
        exact ⟨⟨hx,hb⟩,fun h => ha.not_ge h.2⟩
      · rintro ⟨⟨hx,hb⟩,h⟩
        exact ⟨hx,lt_of_not_ge fun ha => h ⟨hx,ha⟩,hb⟩
    rw [he]
    exact (clippedCube_closed _ _).measurableSet.diff (clippedCube_closed _ _).measurableSet
  have he : A∪T=B := by
    ext x
    change ((_ ∧ ∑ i,x i ≤ a) ∨ (_ ∧ a < ∑ i,x i ∧ ∑ i,x i ≤ b)) ↔
      (_ ∧ ∑ i,x i ≤ b)
    constructor
    · rintro (⟨h,ha⟩|⟨h,_,hb⟩)
      · exact ⟨h,ha.trans hab⟩
      · exact ⟨h,hb⟩
    · rintro ⟨h,hb⟩
      exact (le_or_gt (∑ i,x i) a).elim (fun ha => Or.inl ⟨h,ha⟩) (fun ha => Or.inr ⟨h,ha,hb⟩)
  have hvol : volume B = volume A + volume T := he ▸ measure_union hd hT
  have hUT : volume U = volume T := by
    apply le_antisymm
    · have hu : U ⊆ T∪{x : Fin (n+1) → ℝ | ∑ i,x i=a} := by
        rintro x ⟨hx,ha,hb⟩
        exact (lt_or_eq_of_le ha).elim (fun h => Or.inl ⟨hx,h,hb⟩) (fun h => Or.inr h.symm)
      refine (measure_mono hu).trans ?_
      refine (measure_union_le _ _).trans ?_
      simp [sumLevel_volume_zero]
    · exact measure_mono (fun x hx => ⟨hx.1,hx.2.1.le,hx.2.2⟩)
  change (volume U).toReal = (volume B).toReal-(volume A).toReal
  rw [hUT,hvol,ENNReal.toReal_add (volume_finite_of_subset_coordinateCube fun _ hx => hx.1)
    (volume_finite_of_subset_coordinateCube fun _ hx => hx.1)]
  ring

theorem core_eq_cubeSlab (n : ℕ) : core n = cubeSlab n (-1) 1 := by
  ext x
  change (x ∈ coordinateCube n ∧ |∑ i, x i| ≤ 1) ↔
    (x ∈ coordinateCube n ∧ -1 ≤ ∑ i,x i ∧ ∑ i,x i ≤ 1)
  rw [abs_le]

noncomputable def cubeCDFExpr (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (n+1),
    (-1 : ℝ)^j * (n.choose j : ℝ) * (max 0 ((n:ℝ)+t-2*j))^n) / (n.factorial : ℝ)

/-- Irwin–Hall in its classical geometric form, scaled from [0,1]^n to [-1,1]^n. -/
def CubeCDFTheorem : Prop :=
  ∀ n : ℕ, 0<n → ∀ t : ℝ,
    (volume (clippedCube n t)).toReal = cubeCDFExpr n t

noncomputable def coreVolume (n : ℕ) : ℝ := (volume (core n)).toReal
noncomputable def coordinateFacetVolume (n : ℕ) : ℝ := (volume (cubeSlab n (-2) 0)).toReal

theorem coreVolume_of_CDF (h : CubeCDFTheorem) (n : ℕ) :
    coreVolume (n+1) = cubeCDFExpr (n+1) 1 - cubeCDFExpr (n+1) (-1) := by
  rw [coreVolume,core_eq_cubeSlab,cubeSlab_volume_formula n (by norm_num),h (n+1) (by omega),
    h (n+1) (by omega)]

theorem coordinateFacetVolume_of_CDF (h : CubeCDFTheorem) (n : ℕ) :
    coordinateFacetVolume (n+1) = cubeCDFExpr (n+1) 0 - cubeCDFExpr (n+1) (-2) := by
  rw [coordinateFacetVolume,cubeSlab_volume_formula n (by norm_num),h (n+1) (by omega),
    h (n+1) (by omega)]

theorem coreVolumes_exact (h : CubeCDFTheorem) :
    coreVolume 5 = 88/5 ∧ coreVolume 10 = 381773117/907200 ∧
      coordinateFacetVolume 4 = 22/3 ∧ coordinateFacetVolume 9 = 34706647/181440 := by
  change coreVolume (4+1) = _ ∧ coreVolume (9+1) = _ ∧
    coordinateFacetVolume (3+1) = _ ∧ coordinateFacetVolume (8+1) = _
  rw [coreVolume_of_CDF h 4,coreVolume_of_CDF h 9,
    coordinateFacetVolume_of_CDF h 3,coordinateFacetVolume_of_CDF h 8]
  norm_num [cubeCDFExpr,Finset.sum_range_succ,Nat.choose_succ_succ,max_def,Nat.factorial_succ]

#print axioms coreVolumes_exact
#print axioms cubeSlab_volume_formula
end OSP.Brannen
