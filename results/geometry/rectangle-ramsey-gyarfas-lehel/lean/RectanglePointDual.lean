import RectangleDual
namespace OSP.Rectangle
open Finset

def WeightedPointCover {ι : Type} (F : ι → Rect) (P : Finset (ℝ × ℝ))
    (w : ℝ × ℝ → ℝ) : Prop := by
  classical
  exact (∀ p ∈ P, 0 ≤ w p) ∧ ∀ i, 1 ≤ ∑ p ∈ P.filter ((F i).mem),w p

theorem mass_pattern_iff_point_cover {ι : Type} [Fintype ι] (F : ι → Rect) (x : ℝ) :
    (∃ v, CoverFor (actualPatterns F) v ∧ ∑ S ∈ actualPatterns F,v S = x) ↔
    ∃ P w, WeightedPointCover F P w ∧ ∑ p ∈ P,w p = x := by
  classical
  constructor
  · rintro ⟨v,hv,hx⟩
    have hex (S : Finset ι) : ∃ p, S ∈ actualPatterns F → atPoint F p = S := by
      by_cases hS : S ∈ actualPatterns F
      · obtain ⟨p,hp⟩ := (actualPatterns_iff ..).1 hS
        exact ⟨p,fun _ => hp⟩
      · exact ⟨(0,0),fun h => (hS h).elim⟩
    choose z hz using hex
    have hinj : Set.InjOn z (↑(actualPatterns F) : Set (Finset ι)) := by
      intro s hs t ht h
      rw [← hz s hs, ← hz t ht, h]
    let P := (actualPatterns F).image z
    let w := fun p => v (atPoint F p)
    have hw (S) (hS : S ∈ actualPatterns F) : w (z S) = v S := by simp [w,hz S hS]
    refine ⟨P,w,⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
      rw [hw S hS]
      exact hv.1 S hS
    · intro i
      have hf : P.filter ((F i).mem) = ((actualPatterns F).filter (i ∈ ·)).image z := by
        ext p
        constructor
        · intro hp
          obtain ⟨S,hS,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
          exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hS,by
            rw [← hz S hS,mem_atPoint]; exact (mem_filter.mp hp).2⟩,rfl⟩
        · intro hp
          obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hS).1,by
            rw [← mem_atPoint F _ i,hz S (mem_filter.mp hS).1]
            exact (mem_filter.mp hS).2⟩
      rw [hf,sum_image (hinj.mono (filter_subset ..))]
      exact (hv.2 i).trans (le_of_eq (sum_congr rfl (fun S hS => (hw S (mem_filter.mp hS).1).symm)))
    · rw [show P = _ from rfl,sum_image hinj,←hx]
      exact sum_congr rfl hw
  · rintro ⟨P,w,hw,hx⟩
    let v := fun S => ∑ p ∈ P.filter (fun p => atPoint F p = S),w p
    refine ⟨v,⟨fun S _ => sum_nonneg fun p hp => hw.1 p (mem_filter.mp hp).1,?_⟩,?_⟩
    · intro i
      have hm : Set.MapsTo (atPoint F) ↑(P.filter ((F i).mem)) ↑((actualPatterns F).filter (i ∈ ·)) := by
        intro p hp
        exact mem_filter.mpr ⟨(actualPatterns_iff ..).2 ⟨p,rfl⟩,
          (mem_atPoint ..).2 (mem_filter.mp hp).2⟩
      have hwi := hw.2 i
      rw [← sum_fiberwise_of_maps_to hm w] at hwi
      apply hwi.trans
      apply sum_le_sum
      intro S hS
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      · exact fun p hp _ => hw.1 p (mem_filter.mp hp).1
    · have hm : Set.MapsTo (atPoint F) ↑P ↑(actualPatterns F) := fun p _ =>
        (actualPatterns_iff ..).2 ⟨p,rfl⟩
      rw [←hx,←sum_fiberwise_of_maps_to hm w]

noncomputable def pointFractionalPiercing {ι : Type} (F : ι → Rect) : ℝ :=
  sInf {x : ℝ | ∃ P w, WeightedPointCover F P w ∧ ∑ p ∈ P,w p = x}

theorem fractionalPiercing_eq_point {ι : Type} [Fintype ι] (F : ι → Rect) :
    fractionalPiercing F = pointFractionalPiercing F := by
  unfold fractionalPiercing pointFractionalPiercing
  congr 1
  ext x
  exact mass_pattern_iff_point_cover F x

#print axioms fractionalPiercing_eq_point
end OSP.Rectangle
