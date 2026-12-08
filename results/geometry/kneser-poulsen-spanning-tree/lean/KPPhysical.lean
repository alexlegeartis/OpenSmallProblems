import KPContinuous
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Prod
open scoped BigOperators MeasureTheory
open MeasureTheory
namespace OSP.KPWitness
noncomputable section

def power (b : Bool) (t s : ℝ) (x : E7) (i : Fin 9) : ℝ :=
  ‖x - Z7 t i‖^2 - (radSq b i + s)

def physicalWall (b : Bool) (t s : ℝ) : Set E7 :=
  {x | power b t s x 1 = power b t s x 6 ∧ power b t s x 1 ≤ 0 ∧
    ∀ i : Fin 9, eps b * power b t s x 1 ≤ eps b * power b t s x i}

def hor (x : E7) : E6 := WithLp.toLp 2 (fun j => x (Sum.inl j))
def vert (x : E7) : ℝ := x (Sum.inr ())
def atHeightLoc (x : W6 × W6) (h : ℝ) : E7 := atHeight (fromPair x) h

theorem hor_vert_inverse (x : E7) : atHeight (hor x) (vert x) = x := by
  ext j
  cases j with
  | inl i => rfl
  | inr i => cases i; rfl

def offsetAt (b : Bool) (t : ℝ) (x : E6) : ℝ := radSq b 1 - ‖x - Z t 1‖^2

theorem physicalWall_atHeight (b : Bool) (t s : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : E6) (v : ℝ) :
    atHeight x v ∈ physicalWall b t s ↔
      toPair x ∈ Wall b t ∧ v^2 ≤ s + offsetAt b t x := by
  have h (i : Fin 9) : power b t s (atHeight x v) i =
      ‖x - Z t i‖^2 + v^2 - (radSq b i + s) := by
    rw [power,Z7,atHeight_distance_sq]
  have hd (i : Fin 9) : diffs b t (toPair x) i =
      power b t s (atHeight x v) 1 - power b t s (atHeight x v) i := by
    unfold diffs
    rw [score_is_power b t ht ht',score_is_power b t ht ht',h i,h 1]
    ring
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨he,hbox,hineq⟩
    refine ⟨⟨?_,fun i _ _ => ?_⟩, ?_⟩
    · rw [hd 6,he,sub_self]
    · rw [hd]
      linarith [hineq i]
    · rw [h 1] at hbox
      unfold offsetAt
      linarith
  · rintro ⟨⟨he,hineq⟩,hbox⟩
    refine ⟨?_,?_,?_⟩
    · rw [hd] at he
      exact sub_eq_zero.mp he
    · rw [h 1]
      unfold offsetAt at hbox
      linarith
    · intro i
      by_cases hi : i = 1
      · simp [hi]
      by_cases hj : i = 6
      · have he' := sub_eq_zero.mp ((hd 6).symm.trans he)
        simp [hj,he']
      have hh := hineq i hi hj
      rw [hd] at hh
      linarith

theorem physicalWall_empty_outside (b : Bool) (t s : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hout : t ∉ Times) : physicalWall b t s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [← hor_vert_inverse x] at hx
  have h := (physicalWall_atHeight b t s ht ht' _ _).mp hx
  exact hout ((wall_nonempty_iff b t).mp ⟨_,h.1⟩)

theorem physicalWall_chart (b : Bool) (t s : ℝ) (ht : 0 < t) (ht' : t < 1) :
    physicalWall b t s = (fun w : (Fin 5 → ℝ) × ℝ => atHeight (chartE b t w.1) w.2) ''
      {w | w.1 ∈ Domain b t ∧ w.2^2 ≤ s + offsetAt b t (chartE b t w.1)} := by
  ext x
  constructor
  · intro hx
    rw [← hor_vert_inverse x] at hx
    have h := (physicalWall_atHeight b t s ht.le ht'.le _ _).mp hx
    rw [← wall_image b t ht ht'] at h
    obtain ⟨u,hu,he⟩ := h.1
    have he' : chartE b t u = hor x := by rw [chartE,he,from_to]
    refine ⟨(u,vert x), ⟨hu,?_⟩,?_⟩
    · simp only [he']
      exact h.2
    · change atHeight (chartE b t u) (vert x) = x
      rw [he', hor_vert_inverse]
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    apply (physicalWall_atHeight b t s ht.le ht'.le _ _).mpr
    refine ⟨?_,hv⟩
    simpa [chartE,to_from] using chart_mem b t u ht ht' hu

def offsetParam (b : Bool) (r : Param) := offsetAt b r.1 (chartE b r.1 r.2)

theorem offset_cont (b : Bool) : ContinuousOn (offsetParam b) TimeStrip := by
  unfold offsetParam offsetAt
  exact continuousOn_const.sub
    ((((continuousOn_chartE b).sub
      (((continuous_Z 1).comp continuous_fst).continuousOn)).norm).pow 2)

#print axioms physicalWall_chart
#print axioms physicalWall_empty_outside
end
end OSP.KPWitness
