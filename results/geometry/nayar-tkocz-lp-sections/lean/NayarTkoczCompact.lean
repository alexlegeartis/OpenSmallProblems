import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import NayarTkoczGeometry
namespace OSP.NayarFull
open Set Metric
open scoped NNReal
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RowInjective (a : Fin n → E →L[ℝ] ℝ) : Prop :=
  Function.Injective (fun x : E => fun i => a i x)

theorem row_bound [FiniteDimensional ℝ E] (a : Fin n → E →L[ℝ] ℝ)
    (ha : RowInjective a) :
    ∃ K : ℝ≥0, ∀ x : E, ‖x‖ ≤ K * ‖fun i => a i x‖ := by
  let A : E →ₗ[ℝ] Coord n := LinearMap.pi (fun i => (a i).toLinearMap)
  obtain ⟨K, _, hK⟩ := A.injective_iff_antilipschitz.mp ha
  exact ⟨K, ZeroHomClass.bound_of_antilipschitz A hK⟩

theorem box_closed (a : Fin n → E →L[ℝ] ℝ) (t : Coord n) :
    IsClosed (Box (fun i => a i) t) := by
  have h : Box (fun i => a i) t = ⋂ i, {x | |a i x| ≤ Real.exp (t i)} := by ext x; simp [Box]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le (a i).continuous.abs continuous_const

theorem box_compact [FiniteDimensional ℝ E] (a : Fin n → E →L[ℝ] ℝ)
    (ha : RowInjective a) (t : Coord n) : IsCompact (Box (fun i => a i) t) := by
  let R := 1 + ∑ i, Real.exp (t i)
  have hR : 0 ≤ R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (Real.exp_pos (t i)).le
    dsimp [R]
    positivity
  obtain ⟨K, hK⟩ := row_bound a ha
  refine (isCompact_closedBall (0 : E) ((K : ℝ)*R)).of_isClosed_subset (box_closed a t) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (hK x).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hR).2 (by
    intro i
    rw [Real.norm_eq_abs]
    exact (hx i).trans (by
      have := Finset.single_le_sum (fun j _ => (Real.exp_pos (t j)).le) (Finset.mem_univ i)
      dsimp [R]
      linarith))) K.coe_nonneg)

theorem box_neighborhood (a : Fin n → E →L[ℝ] ℝ) (t : Coord n) :
    Box (fun i => a i) t ∈ nhds (0 : E) := by
  let O : Set E := ⋂ i : Fin n, {x : E | |a i x| < Real.exp (t i)}
  have ho : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt (a i).continuous.abs continuous_const
  have h0 : (0:E) ∈ O := by simp [O, (Real.exp_pos _)]
  exact Filter.mem_of_superset (ho.mem_nhds h0) fun x hx i => (mem_iInter.mp hx i).le

theorem box_convex (a : Fin n → E →L[ℝ] ℝ) (t : Coord n) : Convex ℝ (Box (fun i => a i) t) := by
  have h : Box (fun i => a i) t = ⋂ i, (fun x => a i x) ⁻¹' Icc (-Real.exp (t i)) (Real.exp (t i)) := by
    ext x
    simp [Box, abs_le]
  rw [h]
  exact convex_iInter fun i => (convex_Icc _ _).linear_preimage (a i).toLinearMap

theorem box_neg (a : Fin n → E →L[ℝ] ℝ) (t : Coord n) (x : E) :
    -x ∈ Box (fun i => a i) t ↔ x ∈ Box (fun i => a i) t := by simp [Box]

theorem actual_energy_continuous (a : Fin n → E →L[ℝ] ℝ) {p : ℝ} (hp : 0 ≤ p) (t : Coord n) :
    Continuous (energy (fun i => a i) p t) := by
  unfold energy
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.mul (a i).continuous.abs).rpow_const
    (fun _ => Or.inr hp)

theorem section_subset_box (a : Fin n → E →L[ℝ] ℝ) {p : ℝ} (hp : 0 < p) (t : Coord n) :
    Section (fun i => a i) p t ⊆ Box (fun i => a i) t := by
  intro x hx i
  change (∑ j, (Real.exp (-t j) * |a j x|)^p) ≤ 1 at hx
  have hi := (Finset.single_le_sum
    (f := fun j => (Real.exp (-t j) * |a j x|)^p)
    (fun j _ => Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) _)
      (Finset.mem_univ i)).trans hx
  rw [← Real.one_rpow p] at hi
  have := (Real.rpow_le_rpow_iff (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_one hp).1 hi
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
  exact this

theorem section_compact [FiniteDimensional ℝ E] (a : Fin n → E →L[ℝ] ℝ)
    (ha : RowInjective a) {p : ℝ} (hp : 0 < p) (t : Coord n) :
    IsCompact (Section (fun i => a i) p t) :=
  (box_compact a ha t).of_isClosed_subset (isClosed_le (actual_energy_continuous a hp.le t)
    continuous_const) (section_subset_box a hp t)

theorem section_neighborhood (a : Fin n → E →L[ℝ] ℝ) {p : ℝ} (hp : 0 < p) (t : Coord n) :
    Section (fun i => a i) p t ∈ nhds (0 : E) := by
  let O := {x : E | energy (fun i => a i) p t x < 1}
  have ho : IsOpen O := isOpen_lt (actual_energy_continuous a hp.le t) continuous_const
  have h0 : (0:E) ∈ O := by simp [O, energy, Real.zero_rpow hp.ne']
  apply Filter.mem_of_superset (ho.mem_nhds h0)
  intro x hx
  change energy (fun i => a i) p t x ≤ 1
  exact le_of_lt (show energy (fun i => a i) p t x < 1 from hx)

#print axioms section_neighborhood
#print axioms section_compact
#print axioms box_compact
#print axioms box_neighborhood
#print axioms box_convex
end
end OSP.NayarFull
