import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace OSP.Rectangle
open Finset
structure Rect where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  horiz : left ≤ right
  vert : bottom ≤ top

def Rect.mem (R : Rect) (p : ℝ × ℝ) : Prop :=
  R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top

def Meets (R S : Rect) : Prop := ∃ p, R.mem p ∧ S.mem p

theorem meets_iff (R S : Rect) :
    Meets R S ↔ R.left ≤ S.right ∧ S.left ≤ R.right ∧
      R.bottom ≤ S.top ∧ S.bottom ≤ R.top := by
  constructor
  · rintro ⟨p, hR, hS⟩
    exact ⟨hR.1.trans hS.2.1,hS.1.trans hR.2.1,hR.2.2.1.trans hS.2.2.2,
      hS.2.2.1.trans hR.2.2.2⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨(max R.left S.left, max R.bottom S.bottom),
      ⟨le_max_left ..,max_le R.horiz h₂,le_max_left ..,max_le R.vert h₄⟩,
      ⟨le_max_right ..,max_le h₁ S.horiz,le_max_right ..,max_le h₃ S.vert⟩⟩

def Clique {ι : Type*} (F : ι → Rect) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, Meets (F i) (F j)

def Independent {ι : Type*} (F : ι → Rect) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Meets (F i) (F j)

theorem helly {ι : Type*} (F : ι → Rect) (s : Finset ι) (hs : s.Nonempty)
    (h : Clique F s) : ∃ p, ∀ i ∈ s, (F i).mem p := by
  classical
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => (F i).left) hs
  obtain ⟨j,hj,hmax'⟩ := s.exists_max_image (fun i => (F i).bottom) hs
  exact ⟨((F i).left,(F j).bottom),fun k hk =>
    ⟨hmax k hk,(meets_iff _ _).mp (h i hi k hk) |>.1,
      hmax' k hk,(meets_iff _ _).mp (h j hj k hk) |>.2.2.1⟩⟩

theorem positive_clique {ι : Type*} (F : ι → Rect) (i : ι) :
    Meets (F i) (F i) := (meets_iff _ _).2 ⟨(F i).horiz,(F i).horiz,(F i).vert,(F i).vert⟩

end OSP.Rectangle
