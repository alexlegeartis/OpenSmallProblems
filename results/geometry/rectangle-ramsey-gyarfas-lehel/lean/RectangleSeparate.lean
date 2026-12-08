import RectangleBlowup
namespace OSP.Rectangle
open Finset

def Rect.translateX (R : Rect) (a : ℝ) : Rect where
  left := R.left + a
  right := R.right + a
  bottom := R.bottom
  top := R.top
  horiz := by linarith [R.horiz]
  vert := R.vert

theorem disjoint_copies {ι : Type*} [Fintype ι] (F : ι → Rect) (k : ℕ) :
    ∃ G : Fin k × ι → Rect, ∀ x y, Meets (G x) (G y) ↔
      x.1 = y.1 ∧ Meets (F x.2) (F y.2) := by
  classical
  let B : ℝ := 1 + ∑ i, (|(F i).left| + |(F i).right|)
  have hB : ∀ i, |(F i).left| + |(F i).right| < B := by
    intro i
    dsimp [B]
    have hh := Finset.single_le_sum
      (f := fun i => |(F i).left| + |(F i).right|) (fun j _ => by positivity) (mem_univ i)
    linarith
  have hsep (i j : ι) : (F i).right - (F j).left < 2*B := by
    linarith [hB i,hB j,le_abs_self (F i).right,neg_le_abs (F j).left,
      abs_nonneg (F i).left,abs_nonneg (F j).right]
  refine ⟨fun x => (F x.2).translateX ((x.1.val:ℝ)*(2*B)), ?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩
  have h0 : 0 ≤ (2:ℝ)*B := by dsimp [B]; positivity
  constructor
  · intro H
    rw [meets_iff] at H
    rcases H with ⟨h₁,h₂,h₃,h₄⟩
    simp only [Rect.translateX, Prod.fst,Prod.snd] at h₁ h₂ h₃ h₄
    change (F i).left + (a.val:ℝ)*(2*B) ≤ (F j).right + (b.val:ℝ)*(2*B) at h₁
    change (F j).left + (b.val:ℝ)*(2*B) ≤ (F i).right + (a.val:ℝ)*(2*B) at h₂
    have hab : a=b := by
      apply Fin.ext
      by_contra h
      rcases lt_or_gt_of_ne h with hh|hh
      · have hh' : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast hh
        have hm := mul_le_mul_of_nonneg_right hh' h0
        nlinarith [hsep i j]
      · have hh' : (b.val:ℝ) + 1 ≤ a.val := by exact_mod_cast hh
        have hm := mul_le_mul_of_nonneg_right hh' h0
        nlinarith [hsep j i]
    subst b
    exact ⟨rfl,(meets_iff _ _).mpr ⟨by linarith,by linarith,h₃,h₄⟩⟩
  · rintro ⟨h,H⟩
    change a=b at h
    subst b
    rw [meets_iff] at H ⊢
    simpa [Rect.translateX] using H

end OSP.Rectangle
