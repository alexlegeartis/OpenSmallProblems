import CylinderAreas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace OSP.Cylinder
open MeasureTheory
noncomputable section

def vol3 (P : Set V) : ℝ := (volume P).toReal
def shadow (P : Set V) (a b : V) : Set (Fin 2 → ℝ) :=
  (fun x => ![dot x a, dot x b]) '' P
def projectionArea (P : Set V) (a b : V) : ℝ := (volume (shadow P a b)).toReal
def Frame (u a b : V) : Prop :=
  dot u u=1 ∧ dot a a=1 ∧ dot b b=1 ∧ dot u a=0 ∧ dot u b=0 ∧ dot a b=0

/-- Ordinary pyramid volume and Cauchy projection formulas, in a finite normalized
halfspace model with distinct triangle facets. Cross products certify outward area
vectors up to sign; positive multiples of the supplied normals set the sign. -/
def ClassicalPolyhedralFormulas : Prop :=
  ∀ (L : Type) [Fintype L] (P : Set V) (n p q r : L → V) (areaScale : L → ℝ),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    Function.Injective n → (∀ l, n l ≠ 0) →
    P = {x | ∀ l, dot (n l) x ≤ 1} →
    (∀ l, {x∈P | dot (n l) x=1}=convexHull ℝ {p l,q l,r l}) →
    (∀ l, 0 < areaScale l ∧
      (cross3 (q l-p l) (r l-p l) = (2*areaScale l) • n l ∨
       cross3 (q l-p l) (r l-p l) = (-(2*areaScale l)) • n l)) →
    vol3 P = (∑ l, areaScale l)/3 ∧
    ∀ u a b, Frame u a b →
      projectionArea P a b = (∑ l, areaScale l* |dot (n l) u|)/2

theorem body_actual_measures (h : ClassicalPolyhedralFormulas) :
    vol3 body = 8*t^2 ∧
    ∀ u a b, Frame u a b → projectionArea body a b = t^2/2 * ∑ l : Label, |dot (normal l) u| := by
  obtain ⟨hv,hp⟩ := h Label body normal tv₀ tv₁ tv₂ (fun _ => t^2)
    body_compact (convex_convexHull ℝ _) zero_interior normal_injective normal_nonzero
    body_normal_description face_data (fun l => ⟨by norm_num [t],cross_exact l⟩)
  constructor
  · rw [hv,Finset.sum_const,Finset.card_univ,card_labels]
    simp [nsmul_eq_mul]
    ring
  · intro u a b hab
    rw [hp u a b hab,← Finset.mul_sum]
    ring

#print axioms body_actual_measures
end
end OSP.Cylinder
