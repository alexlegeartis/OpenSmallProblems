import BarkerLiftGeometry
import BarkerBodyEquality
import BarkerCircleFull

open Set
namespace OSP.Barker

/-- Two planar bodies with a common interior disk and equal lengths of chords
    cut out by its tangent lines, parameterized by outward normal angle. -/
structure EqualTangentChords (r : ℝ) (K L : Set ℂ) : Prop where
  r_pos : 0 < r
  K_compact : IsCompact K
  L_compact : IsCompact L
  K_convex : Convex ℝ K
  L_convex : Convex ℝ L
  disk_K : Metric.closedBall (0 : ℂ) r ⊆ interior K
  disk_L : Metric.closedBall (0 : ℂ) r ⊆ interior L
  chord_eq : ∀ x,
    let P := tangentProfileOf r_pos K_compact K_convex disk_K
    let Q := tangentProfileOf r_pos L_compact L_convex disk_L
    dist (onTangent r x (P.a x)) (onTangent r x (-(P.b x))) =
      dist (onTangent r x (Q.a x)) (onTangent r x (-(Q.b x)))

namespace EqualTangentChords
variable {r : ℝ} {K L : Set ℂ} (h : EqualTangentChords r K L)

noncomputable def KP := tangentProfileOf h.r_pos h.K_compact h.K_convex h.disk_K
noncomputable def LP := tangentProfileOf h.r_pos h.L_compact h.L_convex h.disk_L

noncomputable def klift := h.KP.lift h.r_pos h.K_convex (zero_inside h.r_pos h.disk_K)
noncomputable def llift := h.LP.lift h.r_pos h.L_convex (zero_inside h.r_pos h.disk_L)

theorem equation : TangentEquation r h.klift h.llift := by
  let P := h.KP
  let Q := h.LP
  have zK := zero_inside h.r_pos h.disk_K
  have zL := zero_inside h.r_pos h.disk_L
  refine ⟨h.r_pos,P.lift_periodic h.r_pos h.K_convex zK,Q.lift_periodic h.r_pos h.L_convex zL,
    P.lift_disp h.r_pos h.K_convex zK,Q.lift_disp h.r_pos h.L_convex zL,?_⟩
  intro x
  have e : dist (onTangent r x (P.a x)) (onTangent r x (-(P.b x))) =
      dist (onTangent r x (Q.a x)) (onTangent r x (-(Q.b x))) := h.chord_eq x
  rw [P.chord_length,Q.chord_length] at e
  change LiftPair.arm r (P.lift h.r_pos h.K_convex zK x-x) -
    LiftPair.arm r (Q.lift h.r_pos h.L_convex zL x-x) =
    LiftPair.arm r ((P.lift h.r_pos h.K_convex zK).symm x-x) -
    LiftPair.arm r ((Q.lift h.r_pos h.L_convex zL).symm x-x)
  rw [P.lift_arm_out,Q.lift_arm_out,P.lift_arm_in,Q.lift_arm_in]
  linarith

theorem eq_of_lift_eq (e : h.klift = h.llift) : K=L := by
  apply equal_body_of_positive_arms h.r_pos h.KP h.LP h.K_convex h.L_convex
    (zero_inside h.r_pos h.disk_K) (zero_inside h.r_pos h.disk_L)
  ext x
  rw [← h.KP.lift_arm_out h.r_pos h.K_convex (zero_inside h.r_pos h.disk_K) x,
    ← h.LP.lift_arm_out h.r_pos h.L_convex (zero_inside h.r_pos h.disk_L) x]
  change LiftPair.arm r (h.klift x-x) = LiftPair.arm r (h.llift x-x)
  rw [e]

end EqualTangentChords

/-- Barker–Larman even-period reduction for actual compact convex subsets of the plane.
    Each disagreement component on the circle has least period q for both tangent maps. -/
theorem barker_larman_even_period {r : ℝ} {K L : Set ℂ}
    (h : EqualTangentChords r K L) (hne : K ≠ L) :
    let P := h.equation.liftPair
    (∃ x : P.Circle, P.Fcirc x = P.Gcirc x) ∧
    (∀ x : P.Circle, P.Fcirc x = P.Gcirc x →
        P.Fcirc (P.Fcirc x) = P.Gcirc (P.Fcirc x) ∧
        P.Fcirc (P.Finv x) = P.Gcirc (P.Finv x)) ∧
    ∃ p q : ℕ, 0<p ∧ 4≤q ∧ Even q ∧ p.Coprime q ∧
      RotationIs h.klift (2*Real.pi) (p/q) ∧ RotationIs h.llift (2*Real.pi) (p/q) ∧
      ∀ y : P.Circle, y ∈ P.mismatch →
        let Z := connectedComponentIn P.mismatch y
        (P.Fcirc^[q]) '' Z = Z ∧ (P.Gcirc^[q]) '' Z = Z ∧
        (∀ n, 0<n → (P.Fcirc^[n]) '' Z = Z → q≤n) ∧
        (∀ n, 0<n → (P.Gcirc^[n]) '' Z = Z → q≤n) :=
  tangent_equation_circle_period h.equation (fun e => hne (h.eq_of_lift_eq e))

theorem barker_larman_unique_of_no_even_rotation {r : ℝ} {K L : Set ℂ}
    (h : EqualTangentChords r K L)
    (hn : ¬ ∃ p q : ℕ, 0<p ∧ 4≤q ∧ Even q ∧ p.Coprime q ∧
      RotationIs h.klift (2*Real.pi) (p/q)) : K=L :=
  h.eq_of_lift_eq (unique_of_no_even_rotation h.equation hn)

#print axioms barker_larman_even_period
#print axioms barker_larman_unique_of_no_even_rotation

end OSP.Barker
