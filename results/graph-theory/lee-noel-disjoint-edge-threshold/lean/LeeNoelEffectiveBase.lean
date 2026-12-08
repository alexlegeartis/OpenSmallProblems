import LeeNoelMain
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
namespace OSP.LeeNoel
noncomputable section
open Set MeasureTheory
open scoped ENNReal

structure FiniteProfileGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symmetry : ∀ i j, adj i j = adj j i
  diagonal : ∀ i, adj i i = false

def gridLabel (m : ℕ) (x : ℝ) : Fin (m+1) :=
  if h : ⌊(m+1:ℕ) * x⌋₊ < m+1 then ⟨⌊(m+1:ℕ) * x⌋₊,h⟩ else 0

theorem gridLabel_measurable (m : ℕ) : Measurable (gridLabel m) := by
  let f : ℕ → Fin (m+1) := fun a => if h : a < m+1 then ⟨a,h⟩ else 0
  have hm : Measurable (fun x : ℝ => ⌊(m+1:ℕ)*x⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_of_countable f).comp hm

theorem gridLabel_at {m : ℕ} {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (i : Fin (m+1)) :
    gridLabel m x = i ↔ x ∈ Ico (((i:ℕ):ℝ)/(m+1:ℕ)) ((((i:ℕ):ℝ)+1)/(m+1:ℕ)) := by
  have hn : (0:ℝ) < (m+1:ℕ) := by exact_mod_cast (Nat.zero_lt_succ m)
  have hnx : 0 ≤ (m+1:ℕ)*x := mul_nonneg hn.le hx.1
  have hfloor : ⌊(m+1:ℕ)*x⌋₊ < m+1 := by
    exact (Nat.floor_lt hnx).2 (by linarith only [mul_lt_mul_of_pos_left hx.2 hn])
  rw [gridLabel,dif_pos hfloor]
  change (⟨⌊(m+1:ℕ)*x⌋₊,hfloor⟩ : Fin (m+1)) = i ↔ _
  rw [Fin.ext_iff, Nat.floor_eq_iff hnx]
  change _ ↔ _ ∧ _
  rw [div_le_iff₀ hn,lt_div_iff₀ hn]
  simp only [mul_comm x]

def gridMeasure (m : ℕ) : Measure (Fin (m+1)) := Measure.map (gridLabel m) unitMeasure
instance (m : ℕ) : IsProbabilityMeasure (gridMeasure m) :=
  Measure.isProbabilityMeasure_map (gridLabel_measurable m).aemeasurable

theorem grid_measure_real (m : ℕ) (i : Fin (m+1)) :
    (gridMeasure m).real {i} = 1/(m+1:ℕ) := by
  have hn : (0:ℝ) < (m+1:ℕ) := by positivity
  have hi : (((i:ℕ):ℝ)+1) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have hset : gridLabel m ⁻¹' ({i} : Set (Fin (m+1))) ∩ Ico (0:ℝ) 1 =
      Ico (((i:ℕ):ℝ)/(m+1:ℕ)) ((((i:ℕ):ℝ)+1)/(m+1:ℕ)) := by
    ext x
    constructor
    · rintro ⟨hx,hlim⟩
      exact (gridLabel_at hlim i).1 hx
    · intro hx
      have hlim : x ∈ Ico (0:ℝ) 1 := ⟨(by positivity : (0:ℝ) ≤ ((i:ℕ):ℝ)/(m+1:ℕ)).trans hx.1,
        hx.2.trans_le ((div_le_iff₀ hn).2 (by simpa using hi))⟩
      exact ⟨(gridLabel_at hlim i).2 hx,hlim⟩
  have ha : Icc (0:ℝ) 1 =ᵐ[volume] Ico (0:ℝ) 1 := by
    refine (ae_iff.2 ?_)
    refine measure_mono_null (t := ({1}:Set ℝ)) ?_ (measure_singleton _)
    intro x
    intro h
    change ¬ ((x ∈ Icc (0:ℝ) 1) = (x ∈ Ico (0:ℝ) 1)) at h
    change x = 1
    by_contra hz
    apply h
    apply propext
    exact ⟨fun hx => ⟨hx.1,lt_of_le_of_ne hx.2 hz⟩,fun hx => ⟨hx.1,hx.2.le⟩⟩
  have hm : volume (gridLabel m ⁻¹' ({i}:Set (Fin (m+1))) ∩ Icc (0:ℝ) 1) =
      volume (gridLabel m ⁻¹' ({i}:Set (Fin (m+1))) ∩ Ico (0:ℝ) 1) :=
    measure_congr (Filter.EventuallyEq.inter (Filter.EventuallyEq.rfl) ha)
  unfold Measure.real
  rw [gridMeasure,Measure.map_apply (gridLabel_measurable m) (measurableSet_singleton i),
    unitMeasure,Measure.restrict_apply ((gridLabel_measurable m) (measurableSet_singleton i)),
    hm,hset,Real.volume_Ico]
  have hd : (((i:ℕ):ℝ)+1)/(m+1:ℕ)-((i:ℕ):ℝ)/(m+1:ℕ) = (1:ℝ)/(m+1:ℕ) := by ring
  rw [hd,ENNReal.toReal_ofReal (by positivity)]

def boolWeight (b : Bool) : ℝ := if b then 1 else 0

def ofFinite (m : ℕ) (G : FiniteProfileGraph (m+1)) : Graphon where
  w := fun z => boolWeight (G.adj (gridLabel m z.1) (gridLabel m z.2))
  measurable := (measurable_of_finite
    (fun z : Fin (m+1) × Fin (m+1) => boolWeight (G.adj z.1 z.2))).comp
    (((gridLabel_measurable m).comp measurable_fst).prodMk
     ((gridLabel_measurable m).comp measurable_snd))
  symmetric x y := congrArg boolWeight (G.symmetry _ _)
  bounds z := by cases G.adj (gridLabel m z.1) (gridLabel m z.2) <;> norm_num [boolWeight]

abbrev GridTriple (m : ℕ) := Fin (m+1) × (Fin (m+1) × Fin (m+1))
def gridLabels (m : ℕ) : Triple → GridTriple m :=
  Prod.map (gridLabel m) (Prod.map (gridLabel m) (gridLabel m))
def gridCube (m : ℕ) : Measure (GridTriple m) := (gridMeasure m).prod ((gridMeasure m).prod (gridMeasure m))
instance (m : ℕ) : IsProbabilityMeasure (gridCube m) := by unfold gridCube; infer_instance

theorem grid_labels_preserving (m : ℕ) : MeasurePreserving (gridLabels m) cubeMeasure (gridCube m) := by
  have h : MeasurePreserving (gridLabel m) unitMeasure (gridMeasure m) := ⟨gridLabel_measurable m,rfl⟩
  exact h.prod (h.prod h)

theorem grid_cube_real (m : ℕ) (z : GridTriple m) :
    (gridCube m).real {z} = (1/((m+1:ℕ):ℝ))^3 := by
  rcases z with ⟨i,j,k⟩
  have h1 : ({(i,j,k)} : Set (GridTriple m)) = {i} ×ˢ ({j} ×ˢ {k}) := by ext z; simp [Prod.ext_iff, and_assoc]
  rw [h1,gridCube,measureReal_prod_prod,measureReal_prod_prod,grid_measure_real,grid_measure_real,grid_measure_real]
  ring

theorem grid_expectation (m : ℕ) (f : GridTriple m → ℝ) :
    (∫ z, f (gridLabels m z) ∂cubeMeasure) =
      (∑ z, f z)/(((m+1:ℕ):ℝ)^3) := by
  have hf : Measurable f := measurable_of_finite _
  have he : (∫ z, f (gridLabels m z) ∂cubeMeasure) = ∫ z, f z ∂(gridCube m) := by
    rw [← (grid_labels_preserving m).map_eq]
    exact (integral_map (grid_labels_preserving m).measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hi : Integrable f (gridCube m) := Integrable.of_bound hf.aestronglyMeasurable (∑ x, ‖f x‖)
    (Filter.Eventually.of_forall fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x))
  rw [he,integral_fintype hi]
  simp_rw [grid_cube_real,smul_eq_mul, ← Finset.mul_sum]
  simp [one_div_pow,div_eq_inv_mul]

def rationalMoments (m : ℕ) (G : FiniteProfileGraph (m+1)) : ℚ × ℚ × ℚ :=
  let w := fun (i j : Fin (m+1)) => if G.adj i j then (1:ℚ) else 0
  let norm := (((m+1:ℕ):ℚ)^3)
  ((∑ z : GridTriple m, w z.1 z.2.1)/norm,
   (∑ z : GridTriple m, w z.1 z.2.1*w z.2.1 z.2.2*w z.2.2 z.1)/norm,
   (∑ z : GridTriple m, (1-w z.1 z.2.1)*(1-w z.2.1 z.2.2)*(1-w z.2.2 z.1))/norm)

theorem rationalMoments_exact (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    ((rationalMoments m G).1:ℝ) = e (ofFinite m G) ∧
    ((rationalMoments m G).2.1:ℝ) = tri (ofFinite m G) ∧
    ((rationalMoments m G).2.2:ℝ) = tri (complement (ofFinite m G)) := by
  refine ⟨?_,?_,?_⟩
  · change _ = ∫ z, (fun c : GridTriple m => boolWeight (G.adj c.1 c.2.1)) (gridLabels m z) ∂cubeMeasure
    rw [grid_expectation m (fun c : GridTriple m => boolWeight (G.adj c.1 c.2.1))]
    push_cast [rationalMoments]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    cases G.adj z.1 z.2.1 <;> cases G.adj z.2.1 z.2.2 <;> cases G.adj z.2.2 z.1 <;>
      norm_num [boolWeight]
  · change _ = ∫ z, (fun c : GridTriple m => boolWeight (G.adj c.1 c.2.1)*boolWeight (G.adj c.2.1 c.2.2)*
      boolWeight (G.adj c.2.2 c.1)) (gridLabels m z) ∂cubeMeasure
    rw [grid_expectation m (fun c : GridTriple m => boolWeight (G.adj c.1 c.2.1)*boolWeight (G.adj c.2.1 c.2.2)*
      boolWeight (G.adj c.2.2 c.1))]
    push_cast [rationalMoments]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    cases G.adj z.1 z.2.1 <;> cases G.adj z.2.1 z.2.2 <;> cases G.adj z.2.2 z.1 <;>
      norm_num [boolWeight]
  · change _ = ∫ z, (fun c : GridTriple m => (1-boolWeight (G.adj c.1 c.2.1))*
      (1-boolWeight (G.adj c.2.1 c.2.2))*(1-boolWeight (G.adj c.2.2 c.1))) (gridLabels m z) ∂cubeMeasure
    rw [grid_expectation m (fun c : GridTriple m => (1-boolWeight (G.adj c.1 c.2.1))*
      (1-boolWeight (G.adj c.2.1 c.2.2))*(1-boolWeight (G.adj c.2.2 c.1)))]
    push_cast [rationalMoments]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    cases G.adj z.1 z.2.1 <;> cases G.adj z.2.1 z.2.2 <;> cases G.adj z.2.2 z.1 <;>
      norm_num [boolWeight]

#print axioms rationalMoments_exact

end
end OSP.LeeNoel
