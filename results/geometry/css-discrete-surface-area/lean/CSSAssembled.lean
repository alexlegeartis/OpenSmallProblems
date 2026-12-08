import CSSChord
import CSSRadius

namespace OSP.CSS
open Finset
open scoped BigOperators

/-- The covering inequality in the chord-length form of CSS Lemma 4.1. -/
theorem radius_le_half_reciprocal_chords {ι E : Type*} [Fintype ι] [Nontrivial ι]
    [AddCommGroup E] [Module ℝ E] (L : AddSubgroup E) (p : ι→E) (A : ι→ℕ) (c : ι→ℝ)
    (hp : ∀ i,p i∈L) (hA : ∀ i,0<A i) (hc : ∀ i,0<c i)
    (hspan : Submodule.span ℝ (Set.range p)=⊤)
    (hrel : ∑ i,(A i:ℝ) • p i = 0)
    (hv : AffineIndependent ℝ (fun i => (c i)⁻¹ • p i)) :
    let S := convexHull ℝ (Set.range (fun i => (c i)⁻¹ • p i))
    radius S L ≤ (∑ i,(chordInRayUnits S (p i))⁻¹)/2 := by
  classical
  let D : ℝ := ∑ i,(A i:ℝ)*c i
  have hD : 0<D := sum_pos (fun i _ => mul_pos (by exact_mod_cast hA i) (hc i)) univ_nonempty
  let b (i : ι) : ℝ := (A i:ℝ)*c i/D
  have hb : ∀ i,0<b i := fun i => div_pos (mul_pos (by exact_mod_cast hA i) (hc i)) hD
  have hbs : ∑ i,b i = 1 := by
    simp only [b,← Finset.sum_div]
    exact div_self hD.ne'
  have hbz : (∑ i,b i • ((c i)⁻¹ • p i))=0 := by
    rw [← smul_zero D⁻¹]
    conv_rhs => rw [←hrel]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_smul,b]
    congr 1
    field_simp [(hc i).ne',hD.ne']
  dsimp only
  refine (radius_le_from_positive_relation L p A c hp hA hc hspan hrel).trans_eq ?_
  rw [radiusScale_eq_half_bary A c D rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨k,hkj⟩ := exists_ne j
  exact (chord_in_primitive_ray p c b hc hv hb hbs hbz j k hkj).symm

#print axioms radius_le_half_reciprocal_chords
end OSP.CSS
