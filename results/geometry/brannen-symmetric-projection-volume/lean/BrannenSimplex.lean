import BrannenFinal

namespace OSP.Brannen
open MeasureTheory

def simplexChart (n : ℕ) : Set (Fin n → ℝ) := liftCore ⁻¹' simplexSection n

def coordinateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0≤x i) ∧ ∑ i,x i ≤ 1}

noncomputable def toSimplexChart {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 1-((n:ℝ)+1)*x i

theorem simplexChart_parameterized (n : ℕ) :
    toSimplexChart '' coordinateSimplex n = simplexChart n := by
  ext y
  have hge : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hs (u : Fin n → ℝ) : ∑ i,toSimplexChart u i = n-((n:ℝ)+1)*(∑ i,u i) := by
    simp [toSimplexChart,Finset.sum_sub_distrib,←Finset.mul_sum]
  have hchar : y ∈ simplexChart n ↔ (∀ i, y i ≤ 1) ∧ -1 ≤ ∑ i,y i := by
    change ((∑ i,liftCore y i)=0 ∧ ∀ i,liftCore y i ≤ 1) ↔ _
    have hsum : ∑ i,liftCore y i=0 := by rw [Fin.sum_univ_castSucc]; simp [liftCore]
    simp only [hsum,true_and]
    constructor
    · intro h
      exact ⟨fun i => by simpa [liftCore] using h i.castSucc,
        by have hh := h (Fin.last n); simp only [liftCore,Fin.snoc_last] at hh; linarith⟩
    · rintro ⟨h,h'⟩ i
      refine Fin.lastCases ?_ (fun j => by simpa [liftCore] using h j) i
      simp only [liftCore,Fin.snoc_last]
      linarith
  rw [hchar]
  constructor
  · rintro ⟨u,⟨hu,hU⟩,rfl⟩
    exact ⟨fun i => by dsimp [toSimplexChart]; nlinarith [hu i],by rw [hs]; nlinarith⟩
  · rintro ⟨hy,hsum⟩
    let z : Fin n → ℝ := fun i => (1-y i)/((n:ℝ)+1)
    have hz : toSimplexChart z = y := by
      funext i
      dsimp [toSimplexChart,z]
      field_simp
      ring
    refine ⟨z,⟨fun i => div_nonneg (sub_nonneg.mpr (hy i)) hge.le,?_⟩,hz⟩
    rw [← hz, hs] at hsum
    by_contra! h
    nlinarith

def coreAtChart (n : ℕ) (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | p+x ∈ simplexChart n ∧ p-x ∈ simplexChart n}

lemma lift_add {n : ℕ} (p x : Fin n → ℝ) : liftCore (p+x) = liftCore p + liftCore x := by
  funext i
  refine Fin.lastCases ?_ (fun j => by simp [liftCore]) i
  simp [liftCore,Finset.sum_add_distrib]
  ring

lemma lift_sub {n : ℕ} (p x : Fin n → ℝ) : liftCore (p-x) = liftCore p - liftCore x := by
  funext i
  refine Fin.lastCases ?_ (fun j => by simp [liftCore]) i
  simp [liftCore,Finset.sum_sub_distrib]
  ring

lemma coreAtChart_eq (n : ℕ) (p : Fin n → ℝ) :
    coreAtChart n p = (@liftCore n) ⁻¹' centeredAt n (liftCore p) := by
  ext x
  change (liftCore (p+x) ∈ simplexSection n ∧ liftCore (p-x) ∈ simplexSection n) ↔
    (liftCore p + liftCore x ∈ simplexSection n ∧ liftCore p - liftCore x ∈ simplexSection n)
  rw [lift_add,lift_sub]

theorem coreAtChart_central (n : ℕ) :
    coreAtChart n 0 = core n := by
  rw [coreAtChart_eq]
  have h : liftCore (0 : Fin n → ℝ) = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => by simp [liftCore]) i
    simp [liftCore]
  rw [h,central_chart]

/-- Against every largest fixed-center symmetric section in an actual
affine copy of the standard simplex, rather than against a stipulated core. -/
theorem strict_against_simplex_chart (h : CubeCDFTheorem) (hC : PairedChartCauchy)
    (hP : PolytopeProductBrightness) (p : Fin 10 → ℝ) (hp : p ∈ simplexChart 10)
    (hm : ∀ t ∈ simplexChart 10, volume (coreAtChart 10 t) ≤ volume (coreAtChart 10 p)) :
    projectionRatio (coreAtChart 10 p) <
      projectionRatio (blockProduct (core 5) (core 5)) := by
  have h0 : (0 : Fin 10 → ℝ) ∈ simplexChart 10 := by
    change liftCore 0 ∈ simplexSection 10
    have hsum : ∑ i, (liftCore (0 : Fin 10 → ℝ)) i=0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [liftCore,Fin.snoc_castSucc,Fin.snoc_last,Pi.zero_apply,Finset.sum_const_zero,neg_zero,add_zero]
    refine ⟨hsum,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [liftCore, Fin.snoc_last,Pi.zero_apply,Finset.sum_const_zero,neg_zero,zero_le_one]
    · simp only [liftCore, Fin.snoc_castSucc,Pi.zero_apply,zero_le_one]
  have hp' : liftCore p ∈ simplexSection 10 := hp
  obtain ⟨hle,heq⟩ := centeredAt_unique_chart_max (m:=9) (liftCore p) hp'
  rw [← coreAtChart_eq] at hle
  have hle' : volume (coreAtChart 10 p) ≤ volume (coreAtChart 10 0) := by
    rwa [coreAtChart_central, ← central_chart 10]
  have he : liftCore p = 0 := by
    apply heq
    rw [← coreAtChart_eq, central_chart]
    exact (hle'.trans_eq (congrArg volume (coreAtChart_central 10))).antisymm
      ((congrArg volume (coreAtChart_central 10)).symm.trans_le (hm 0 h0))
  rw [coreAtChart_eq,he,central_chart]
  exact by
    simpa using (lt_div_iff₀ (core10_ratio_positive h hC)).mp
      (projection_counterexample_ratio h hC hP)

#print axioms simplexChart_parameterized
#print axioms strict_against_simplex_chart
end OSP.Brannen

namespace OSP.Brannen
open MeasureTheory

lemma closed_subset_equal_core_of_volume_eq {n : ℕ} {A : Set (Fin n → ℝ)}
    (hc : IsClosed A) (hsub : A ⊆ core n) (hvol : volume A = volume (core n)) :
    A = core n := by
  have hin : (interior (core n)).Nonempty := by
    refine ⟨0,?_⟩
    apply interior_mono (core_ball n)
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (by positivity)
  have he : closure (interior (core n)) = core n :=
    ((core_convex n).closure_interior_eq_closure_of_nonempty_interior hin).trans
      (core_closed n).closure_eq
  apply Set.Subset.antisymm hsub
  intro x hx
  by_contra hnot
  have hU : (interior (core n) \ A).Nonempty := by
    by_contra! hnone
    have hsub' : interior (core n) ⊆ A := by
      intro y hy
      by_contra hya
      exact Set.notMem_empty y (hnone ▸ (show y ∈ interior (core n) \ A from ⟨hy,hya⟩))
    exact hnot (closure_minimal hsub' hc (he.symm ▸ hx))
  have hpos := (isOpen_interior.sdiff hc).measure_pos volume hU
  have hfin : volume A ≠ ⊤ := volume_finite_of_subset_coordinateCube (fun y hy => (hsub hy).1)
  have hzero : volume (core n \ A) = 0 := by
    rw [measure_sdiff hsub hc.measurableSet.nullMeasurableSet hfin,hvol,tsub_self]
  exact hpos.not_ge ((measure_mono (fun y (hy : y ∈ interior (core n) \ A) =>
    show y ∈ core n \ A from ⟨interior_subset hy.1,hy.2⟩)).trans_eq hzero)

/-- No smaller closed subset, even if compared at the same maximal volume, can
replace the full centered section. A is expressed relative to its own center. -/
theorem maximum_closed_symmetric_subset {A : Set (Fin 10 → ℝ)} {p : Fin 10 → ℝ}
    (hp : p ∈ simplexChart 10) (hc : IsClosed A)
    (hs : ∀ x ∈ A, -x ∈ A)
    (hS : ∀ x ∈ A, p+x ∈ simplexChart 10)
    (hMax : volume (core 10) ≤ volume A) : A = core 10 ∧ p = 0 := by
  have hsub : A ⊆ coreAtChart 10 p := by
    intro x hx
    exact ⟨hS x hx,by simpa only [sub_eq_add_neg] using hS (-x) (hs x hx)⟩
  have hp' : liftCore p ∈ simplexSection 10 := hp
  obtain ⟨hle,heq⟩ := centeredAt_unique_chart_max (m:=9) (liftCore p) hp'
  rw [← coreAtChart_eq, central_chart] at hle
  have hEq : volume (coreAtChart 10 p) = volume (core 10) :=
    hle.antisymm (hMax.trans (measure_mono hsub))
  have hz := heq (by rw [← coreAtChart_eq,central_chart]; exact hEq)
  have hpz : p=0 := by
    rw [← drop_lift (x:=p), hz]
    rfl
  subst p
  rw [coreAtChart_central] at hsub
  exact ⟨closed_subset_equal_core_of_volume_eq hc hsub
    ((measure_mono hsub).antisymm hMax),rfl⟩

#print axioms maximum_closed_symmetric_subset
end OSP.Brannen

namespace OSP.Brannen
open MeasureTheory

theorem brannen_symmetric_counterexample (h : CubeCDFTheorem)
    (hC : PairedChartCauchy) (hP : PolytopeProductBrightness) :
    ∃ K : Set (Fin 10 → ℝ), IsCompact K ∧ Convex ℝ K ∧
      0 ∈ interior K ∧ (∀ x, -x ∈ K ↔ x ∈ K) ∧
      ∀ (p : Fin 10 → ℝ) (A : Set (Fin 10 → ℝ)),
        p ∈ simplexChart 10 → IsClosed A → (∀ x ∈ A, -x ∈ A) →
        (∀ x ∈ A, p+x ∈ simplexChart 10) → volume (core 10) ≤ volume A →
        projectionRatio A < projectionRatio K := by
  refine ⟨blockProduct (core 5) (core 5),product_core_compact,product_core_convex,
    product_core_ball,blockProduct_neg,?_⟩
  intro p A hp hc hs hS hMax
  obtain ⟨rfl,_⟩ := maximum_closed_symmetric_subset hp hc hs hS hMax
  simpa using (lt_div_iff₀ (core10_ratio_positive h hC)).mp
    (projection_counterexample_ratio h hC hP)

#print axioms brannen_symmetric_counterexample
end OSP.Brannen
