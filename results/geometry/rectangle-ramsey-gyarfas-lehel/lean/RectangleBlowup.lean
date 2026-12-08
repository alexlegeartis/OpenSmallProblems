import RectangleCore
import Mathlib.Topology.Instances.Real.Lemmas

namespace OSP.Rectangle

def Rect.grow (R : Rect) (e : ℝ) (he : 0 ≤ e) : Rect where
  left := R.left - e
  right := R.right + e
  bottom := R.bottom - e
  top := R.top + e
  horiz := by linarith [R.horiz]
  vert := by linarith [R.vert]

theorem Rect.grow_mem (R : Rect) (e : ℝ) (he : 0 ≤ e) {p : ℝ × ℝ} (h : R.mem p) :
    (R.grow e he).mem p := by
  rcases h with ⟨a,b,c,d⟩
  exact ⟨by dsimp [grow]; linarith,by dsimp [grow]; linarith,
    by dsimp [grow]; linarith,by dsimp [grow]; linarith⟩

theorem stable_overlaps {ι : Type*} [Fintype ι] (F : ι → Rect) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j e f (he : 0 ≤ e) (hf : 0 ≤ f),
      e < δ → f < δ → (Meets ((F i).grow e he) ((F j).grow f hf) ↔ Meets (F i) (F j)) := by
  classical
  let gap (i j : ι) : ℝ := max ((F i).left - (F j).right)
      (max ((F j).left - (F i).right)
       (max ((F i).bottom - (F j).top) ((F j).bottom - (F i).top)))
  have hgap (i j : ι) : Meets (F i) (F j) ↔ gap i j ≤ 0 := by
    simp [gap, meets_iff, max_le_iff, sub_nonpos]
  let D := (Finset.univ : Finset (ι × ι)).filter (fun ij => ¬ Meets (F ij.1) (F ij.2))
  by_cases hD : D.Nonempty
  · obtain ⟨p,hp,hmin⟩ := D.exists_min_image (fun i => gap i.1 i.2) hD
    have hp0 : 0 < gap p.1 p.2 := lt_of_not_ge (fun h => (Finset.mem_filter.mp hp).2 ((hgap ..).2 h))
    refine ⟨gap p.1 p.2/2, by positivity, ?_⟩
    intro i j e f he hf hel hfl
    constructor
    · intro hij
      by_contra h
      have hmin' := hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hlarge : gap i j ≤ e+f := by
        obtain ⟨a,b,c,d⟩ := (meets_iff _ _).1 hij
        simp only [Rect.grow] at a b c d
        dsimp [gap]
        exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      linarith
    · rintro ⟨p,h₁,h₂⟩
      exact ⟨p, (F i).grow_mem e he h₁, (F j).grow_mem f hf h₂⟩
  · refine ⟨1,by norm_num,?_⟩
    intro i j e f he hf _ _
    have hab : Meets (F i) (F j) := by
      by_contra hn
      exact hD ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    exact ⟨fun _ => hab, fun ⟨p,h₁,h₂⟩ => ⟨p,(F i).grow_mem e he h₁,(F j).grow_mem f hf h₂⟩⟩

end OSP.Rectangle

namespace OSP.Rectangle
open Finset

theorem exists_distinct_realization {ι : Type*} [Fintype ι] (F : ι → Rect) :
    ∃ G : ι → Rect, Function.Injective G ∧ ∀ i j, Meets (G i) (G j) ↔ Meets (F i) (F j) := by
  classical
  obtain ⟨δ,hδ,hδ'⟩ := stable_overlaps F
  have aux (s : Finset ι) : ∃ G : ι → Rect, Set.InjOn G (↑s : Set ι) ∧
      ∀ i ∈ s, ∃ e : ℝ, ∃ he : 0 ≤ e, e < δ ∧ G i = (F i).grow e he := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F,by simp [Set.InjOn],by simp⟩
    | @insert i s his ih =>
      obtain ⟨G,hG,heG⟩ := ih
      let forbidden : Finset ℝ := s.image (fun j => (F i).left - (G j).left)
      have hinf : (Set.Ioo (0:ℝ) δ).Infinite := Set.Ioo_infinite hδ
      obtain ⟨e,he,hne⟩ : ∃ e ∈ Set.Ioo (0:ℝ) δ, e ∉ forbidden := by
        by_contra! hh
        exact hinf ((forbidden.finite_toSet).subset hh)
      let Gi := (F i).grow e he.1.le
      have hnew (j) (hj : j ∈ s) : Gi ≠ G j := by
        intro hj'
        apply hne
        refine mem_image.mpr ⟨j,hj,?_⟩
        have hleft := congrArg Rect.left hj'
        change (F i).left - e = (G j).left at hleft
        linarith
      let G' := Function.update G i Gi
      have hsame (j) (hj : j ∈ s) : G' j = G j :=
        Function.update_of_ne (show j ≠ i from fun h => his (h ▸ hj)) Gi G
      have hi' : G' i = Gi := Function.update_self i Gi G
      refine ⟨G',?_,?_⟩
      · intro j hj k hk heq
        have hj' := mem_insert.mp (show j ∈ insert i s from hj)
        have hk' := mem_insert.mp (show k ∈ insert i s from hk)
        rcases hj' with rfl|hj' <;> rcases hk' with rfl|hk'
        · rfl
        · exact (hnew k hk' (by rwa [hi',hsame k hk'] at heq)).elim
        · exact (hnew j hj' (by rw [hsame j hj',hi'] at heq; exact heq.symm)).elim
        · apply hG hj' hk'
          simpa only [hsame j hj',hsame k hk'] using heq
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact ⟨e,he.1.le,he.2,hi'⟩
        · simpa only [hsame j hj] using heG j hj
  obtain ⟨G,hG,heG⟩ := aux univ
  refine ⟨G,fun i j h => hG (mem_univ i) (mem_univ j) h,?_⟩
  intro i j
  obtain ⟨e,he,he',hi⟩ := heG i (mem_univ i)
  obtain ⟨f,hf,hf',hj⟩ := heG j (mem_univ j)
  rw [hi,hj]
  exact hδ' i j e f he hf he' hf'

end OSP.Rectangle
