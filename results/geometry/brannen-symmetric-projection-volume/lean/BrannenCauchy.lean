import BrannenProjection

namespace OSP.Brannen
open MeasureTheory

def normal {n : ℕ} (j : Option (Fin n)) : Fin n → ℝ :=
  match j with
  | none => fun _ => 1
  | some i => fun k => if k=i then 1 else 0

def chosenPivot (n : ℕ) (j : Option (Fin (n+1))) : Fin (n+1) :=
  j.getD (Fin.last n)

lemma dotR_normal_some {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    dotR (normal (some i)) x = x i := by
  unfold dotR normal
  simp [ite_mul]

lemma dotR_normal_none {n : ℕ} (x : Fin n → ℝ) :
    dotR (normal none) x = ∑ i,x i := by simp [dotR,normal]

lemma core_halfspaces (n : ℕ) :
    core n = {x | ∀ j : Option (Fin n), |dotR (normal j) x| ≤ 1} := by
  ext x
  change ((∀ i, |x i|≤1) ∧ |∑ i,x i|≤1) ↔ _
  constructor
  · rintro ⟨h,h'⟩ (j|j)
    · simpa only [dotR_normal_none] using h'
    · simpa only [dotR_normal_some] using h j
  · intro h
    exact ⟨fun i => by simpa only [dotR_normal_some] using h (some i),
      by simpa only [dotR_normal_none] using h none⟩

lemma core_normal_strict (n : ℕ) (hn : 0<n) (j : Option (Fin (n+1))) :
    ∃ x ∈ core (n+1), dotR (normal j) x = 1 ∧
      ∀ k ≠ j, |dotR (normal k) x| < 1 := by
  cases j with
  | none =>
    obtain ⟨x,⟨hx,he⟩,hstrict⟩ := sum_constraint_strict_witness (n:=n+1) (by omega)
    refine ⟨x,hx,by simpa [dotR_normal_none] using he,?_⟩
    rintro (_|i) hi
    · exact False.elim (hi rfl)
    · simpa [dotR_normal_some] using hstrict i
  | some j =>
    obtain ⟨x,⟨hx,he⟩,hcoord,hsum⟩ := coordinate_constraint_strict_witness hn j
    refine ⟨x,hx,by simpa [dotR_normal_some] using he,?_⟩
    rintro (_|i) hi
    · simpa [dotR_normal_none] using hsum
    · simpa [dotR_normal_some] using hcoord i (fun h => hi (congrArg some h))

def projectedFacet {n : ℕ} (K : Set (Fin (n+1) → ℝ)) (v : Fin (n+1) → ℝ)
    (i : Fin (n+1)) : Set (Fin n → ℝ) :=
  (fun x j => x (i.succAbove j)) '' {x ∈ K | dotR v x = 1}

/-- General Cauchy projection formula for a centrally symmetric polytope with
functionally nonredundant paired inequalities. The affine graph area
factor is ‖v‖/|v_i|, for the chosen projection deleting coordinate i. -/
def PairedChartCauchy : Prop :=
  ∀ (n : ℕ) (J : Type) [Fintype J] (K : Set (Fin (n+1) → ℝ))
    (v : J → (Fin (n+1) → ℝ)) (i : J → Fin (n+1)),
    K = {x | ∀ j, |dotR (v j) x|≤1} →
    Bornology.IsBounded K →
    (∀ j, v j (i j) ≠ 0) →
    (∀ j, ∃ x ∈ K, dotR (v j) x=1 ∧ ∀ k ≠ j, |dotR (v k) x|<1) →
    ∀ u, brightness K u =
      ∑ j, (volume (projectedFacet K (v j) (i j))).toReal *
        (|dotR (v j) u| / |v j (i j)|)

lemma coordinate_proj_face (n : ℕ) (i : Fin (n+1)) :
    projectedFacet (core (n+1)) (normal (some i)) i = cubeSlab n (-2) 0 := by
  ext z
  change (∃ x, (x ∈ core (n+1) ∧ dotR (normal (some i)) x=1) ∧
    (fun j => x (i.succAbove j)) = z) ↔ _
  rw [← constant_face_positive_chart i]
  change _ ↔ i.insertNth (1:ℝ) z ∈ coordinateFace i 1
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    rw [dotR_normal_some] at he
    have hrec : i.insertNth (1:ℝ) (fun j => x (i.succAbove j)) = x := by
      funext j
      by_cases hji : j = i
      · subst j
        simpa only [Fin.insertNth_apply_same] using he.symm
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
        exact Fin.insertNth_apply_succAbove _ _ _ _
    rw [hrec]
    exact ⟨hx,he⟩
  · intro h
    refine ⟨_,⟨h.1,?_⟩,?_⟩
    · simpa only [dotR_normal_some] using h.2
    · funext j
      exact Fin.insertNth_apply_succAbove _ _ _ _

lemma sum_proj_face (n : ℕ) :
    projectedFacet (core (n+1)) (normal none) (Fin.last n) = cubeSlab n 0 2 := by
  ext z
  change (∃ x, (x ∈ core (n+1) ∧ dotR (normal none) x=1) ∧
    (fun j => x ((Fin.last n).succAbove j)) = z) ↔ _
  simp only [Fin.succAbove_last, dotR_normal_none]
  rw [← sum_face_positive_chart n]
  change _ ↔ sumFaceMap 1 z ∈ sumFace (n+1) 1
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    have hrec : sumFaceMap 1 (fun j : Fin n => x j.castSucc) = x := by
      funext j
      refine Fin.lastCases ?_ (fun i => by simp [sumFaceMap]) j
      rw [Fin.sum_univ_castSucc] at he
      simp only [sumFaceMap,Fin.snoc_last]
      linarith
    rw [hrec]
    exact ⟨hx,he⟩
  · intro h
    refine ⟨sumFaceMap 1 z,h,?_⟩
    funext j
    exact Fin.snoc_castSucc _ _ _

#print axioms core_normal_strict
#print axioms coordinate_proj_face
#print axioms sum_proj_face
end OSP.Brannen

namespace OSP.Brannen
open MeasureTheory

lemma cubeSlab_closed_general (n : ℕ) (a b : ℝ) : IsClosed (cubeSlab n a b) := by
  rw [cubeSlab,Set.ofPred_and,Set.ofPred_and,coordinateCube_eq]
  exact isClosed_Icc.inter
    ((isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))

lemma reflect_cubeSlab (n : ℕ) :
    (fun x : Fin n → ℝ => -x) ⁻¹' cubeSlab n (-2) 0 = cubeSlab n 0 2 := by
  ext x
  change ((∀ i, |(-x) i| ≤ 1) ∧ -2 ≤ ∑ i,(-x) i ∧ ∑ i,(-x) i ≤ 0) ↔
    ((∀ i, |x i| ≤ 1) ∧ 0 ≤ ∑ i,x i ∧ ∑ i,x i ≤ 2)
  simp only [Pi.neg_apply,abs_neg,Finset.sum_neg_distrib]
  constructor
  · rintro ⟨h,hl,hr⟩
    exact ⟨h,by linarith,by linarith⟩
  · rintro ⟨h,hl,hr⟩
    exact ⟨h,by linarith,by linarith⟩

lemma reflected_slab_volume (n : ℕ) :
    (volume (cubeSlab n 0 2)).toReal = coordinateFacetVolume n := by
  rw [← reflect_cubeSlab, coordinateFacetVolume]
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ => -1
  have hdet : D.det = (-1:ℝ)^n := by simp [D,Matrix.det_diagonal,Finset.prod_const]
  have hm : D.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (by norm_num)
  have hab : |D.det⁻¹| = 1 := by rw [hdet,← inv_pow,abs_pow]; norm_num
  have hfun : (⇑(Matrix.toLin' D) : (Fin n → ℝ) → (Fin n → ℝ)) = (fun x => -x) := by
    funext x i
    simp [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hv := congrArg (fun (μ : Measure (Fin n → ℝ)) => μ (cubeSlab n (-2) 0))
    (Real.map_matrix_volume_pi_eq_smul_volume_pi hm)
  rw [Measure.map_apply (Matrix.toLin' D).continuous_on_pi.measurable
    (cubeSlab_closed_general ..).measurableSet, Measure.smul_apply,hfun,hab] at hv
  simpa using congrArg ENNReal.toReal hv

lemma core_bounded (n : ℕ) : Bornology.IsBounded (core n) := by
  have h : core n ⊆ coordinateCube n := fun _ hx => hx.1
  rw [coordinateCube_eq] at h
  exact isCompact_Icc.isBounded.subset h

theorem core_brightness (hC : PairedChartCauchy) (n : ℕ) (hn : 0<n) (u : Fin (n+1) → ℝ) :
    brightness (core (n+1)) u = diagB (coordinateFacetVolume n) u := by
  have hj (j : Option (Fin (n+1))) : normal j (chosenPivot n j) ≠ 0 := by
    cases j <;> simp [normal,chosenPivot]
  have href := hC n (Option (Fin (n+1))) (core (n+1)) normal (chosenPivot n)
    (core_halfspaces _) (core_bounded _) hj (core_normal_strict n hn) u
  rw [href, Fintype.sum_option]
  have one_none : normal none (Fin.last n) = 1 := rfl
  have one_some (i : Fin (n+1)) : normal (some i) i = 1 := by simp [normal]
  simp only [chosenPivot,Option.getD_some,Option.getD_none,coordinate_proj_face,sum_proj_face,
    reflected_slab_volume,dotR_normal_some,dotR_normal_none,one_none,one_some,abs_one,div_one,diagB,
    coordinateFacetVolume, ← Finset.mul_sum]
  ring

#print axioms reflected_slab_volume
#print axioms core_brightness
end OSP.Brannen

namespace OSP.Brannen
open MeasureTheory

/-- Support-function form of OpenAI (2026), Proposition 3, Equation (5),
for the subclass of bounded polytopes cut out by paired inequalities.
A finite intersection of these slabs contains a neighborhood of the origin. -/
def PolytopeProductBrightness : Prop :=
  ∀ (a b : ℕ) (J L : Type) [Fintype J] [Fintype L]
    (K : Set (Fin a → ℝ)) (K' : Set (Fin b → ℝ))
    (v : J → (Fin a → ℝ)) (w : L → (Fin b → ℝ)),
    2 ≤ a → 2 ≤ b →
    K = {x | ∀ j, |dotR (v j) x|≤1} →
    K' = {x | ∀ j, |dotR (w j) x|≤1} →
    Bornology.IsBounded K → Bornology.IsBounded K' →
    ∀ u, brightness (blockProduct K K') u =
      (volume K').toReal * brightness K (splitFin a b u).1 +
      (volume K).toReal * brightness K' (splitFin a b u).2

theorem projection_comparison (h : CubeCDFTheorem) (hC : PairedChartCauchy)
    (hP : PolytopeProductBrightness) :
    projectionRatio (blockProduct (core 5) (core 5)) / projectionRatio (core 10) =
      181561972207/179919258048 := by
  exact actual_comparison_from_brightness h (core_brightness hC 4 (by decide))
    (core_brightness hC 9 (by decide)) (hP 5 5 (Option (Fin 5)) (Option (Fin 5))
      (core 5) (core 5) normal normal (by decide) (by decide)
      (core_halfspaces _) (core_halfspaces _) (core_bounded _) (core_bounded _))

theorem projection_counterexample_ratio (h : CubeCDFTheorem) (hC : PairedChartCauchy)
    (hP : PolytopeProductBrightness) :
    1 < projectionRatio (blockProduct (core 5) (core 5)) / projectionRatio (core 10) := by
  rw [projection_comparison h hC hP]
  norm_num

#print axioms projection_counterexample_ratio
end OSP.Brannen
