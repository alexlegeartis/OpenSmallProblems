import CSSAssembled
import CSSRaySpan

namespace OSP.CSS
open Finset
open scoped BigOperators

/-- The integer coordinate lattice in real coordinate space. -/
def coordinateLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) :=
  (show (Fin n → ℤ) →+ (Fin n → ℝ) from
    { toFun := fun v j => (v j : ℝ)
      map_zero' := by ext j; simp
      map_add' := by intro x y; ext j; simp }).range

/-- CSS Conjecture C, in its reciprocal-chord form, for a simplex specified by
    its integer rays, positive radial scales, and interior barycentric coordinates.
    To recover lattice lengths, choose the supplied integer ray vectors primitive. -/
theorem conjectureC_chord_form {n : ℕ} [NeZero n] (p : Fin (n+1) → Fin n → ℤ)
    (c b : Fin (n+1) → ℝ) (hc : ∀ i,0<c i) (hb : ∀ i,0<b i)
    (_hbs : (∑ i,b i)=1)
    (hbz : (∑ i,b i • ((c i)⁻¹ • rayReal p i))=0)
    (hspan : Submodule.span ℝ (Set.range (rayReal p))=⊤)
    (hv : AffineIndependent ℝ (fun i => (c i)⁻¹ • rayReal p i)) :
    let S := convexHull ℝ (Set.range (fun i => (c i)⁻¹ • rayReal p i))
    radius S (coordinateLattice n) ≤ (∑ i,(chordInRayUnits S (rayReal p i))⁻¹)/2 := by
  have hu : ∀ i, 0 < b i * (c i)⁻¹ := fun i => mul_pos (hb i) (inv_pos.mpr (hc i))
  have hz : ∑ i,(b i * (c i)⁻¹) • rayReal p i = 0 := by
    simpa only [mul_smul] using hbz
  obtain ⟨A,hA,hAZ⟩ := positive_integer_relation_of_span p hspan _ hu hz
  exact radius_le_half_reciprocal_chords (coordinateLattice n) (rayReal p) A c
    (fun i => ⟨p i,rfl⟩) hA hc hspan hAZ hv

#print axioms conjectureC_chord_form
end OSP.CSS
