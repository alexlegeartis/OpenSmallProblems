import CSSCover
namespace OSP.CSS
open scoped BigOperators

noncomputable def radius {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (L : AddSubgroup E) : ℝ :=
  sInf {a : ℝ | 0≤a ∧ ∀ x : E, ∃ z∈L, ∃ y∈S, x=z+a • y}

theorem radiusScale_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ι→ℕ) (c : ι→ℝ) (hA : ∀ i,0<A i) (hc : ∀ i,0<c i) : 0≤radiusScale A c := by
  obtain ⟨t,ht⟩ := weighted_cyclic_bound A (fun _=>0) c hA hc
  have H : 0≤weightedFract A (fun _=>0) c t := Finset.sum_nonneg
    (fun i _=>mul_nonneg (hc i).le (Int.fract_nonneg _))
  exact H.trans ht

theorem radius_le_from_positive_relation {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (L : AddSubgroup E) (p : ι→E) (A : ι→ℕ) (c : ι→ℝ)
    (hp : ∀ i,p i∈L) (hA : ∀ i,0<A i) (hc : ∀ i,0<c i)
    (hspan : Submodule.span ℝ (Set.range p)=⊤) (hrel : ∑ i,(A i:ℝ) • p i = 0) :
    radius (convexHull ℝ (Set.range (fun i => (c i)⁻¹ • p i))) L ≤ radiusScale A c := by
  unfold radius
  exact csInf_le ⟨0,fun t ht=>ht.1⟩
    ⟨radiusScale_nonneg A c hA hc,covers_from_positive_relation L p A c hp hA hc hspan hrel⟩

theorem radiusScale_eq_half_bary {ι : Type*} [Fintype ι] (A : ι→ℕ) (c : ι→ℝ)
    (D : ℝ) (hD : D=(∑ i,(A i:ℝ)*c i)) :
    radiusScale A c = (∑ i,c i*(1-((A i:ℝ)*c i/D)))/2 := by
  unfold radiusScale
  congr 1
  rw [←hD]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring
#print axioms radius_le_from_positive_relation
#print axioms radiusScale_eq_half_bary
end OSP.CSS
