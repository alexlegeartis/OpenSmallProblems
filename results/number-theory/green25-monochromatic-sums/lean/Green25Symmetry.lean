import Green25Tail
import Mathlib.Logic.Equiv.Fin.Basic

namespace OSP.Green25

def halfMove (H : ℕ) (w : Fin (H*2)) : Fin (H*2) :=
  if h : (w:ℕ) < H then ⟨(w:ℕ)+H,by omega⟩ else ⟨(w:ℕ)-H,by omega⟩

theorem halfMove_lo (H : ℕ) (w : Fin (H*2)) (h : (w:ℕ)<H) :
    (halfMove H w : ℕ) = (w:ℕ)+H := by simp [halfMove,h]

theorem halfMove_hi (H : ℕ) (w : Fin (H*2)) (h : ¬(w:ℕ)<H) :
    (halfMove H w : ℕ) = (w:ℕ)-H := by simp [halfMove,h]

theorem halfMove_involutive (H : ℕ) : Function.Involutive (halfMove H) := by
  intro w
  apply Fin.ext
  by_cases h : (w:ℕ) < H
  · have hv := halfMove_lo H w h
    have hn : ¬ (halfMove H w : ℕ) < H := by omega
    rw [halfMove_hi H _ hn, hv, Nat.add_sub_cancel]
  · have hv := halfMove_hi H w h
    have hh : (halfMove H w : ℕ) < H := by have := w.isLt; omega
    rw [halfMove_lo H _ hh, hv]
    omega

def halfEquiv (H : ℕ) : Fin (H*2) ≃ Fin (H*2) where
  toFun := halfMove H
  invFun := halfMove H
  left_inv := halfMove_involutive H
  right_inv := halfMove_involutive H

noncomputable def lowCentered (H : ℕ) (w : Fin (H*2)) : ℝ :=
    |(w.val : ℝ) - H + 1/2| / (2*(H:ℝ)) - 1/4

theorem lowCentered_neg (H : ℕ) (hH : 0 < H) (w : Fin (H*2)) :
    lowCentered H (halfEquiv H w) = -lowCentered H w := by
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hval := w.isLt
  change lowCentered H (halfMove H w) = _
  by_cases h : (w:ℕ) < H
  · have hcast : ((w:ℕ):ℝ)+1 ≤ H := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hneg : ((w:ℕ):ℝ) - H + 1/2 ≤ 0 := by linarith
    have hpos : 0 ≤ ((w:ℕ):ℝ)+(H:ℝ)-H+1/2 := by
      have hw0 : (0:ℝ) ≤ ((w:ℕ):ℝ) := by positivity
      linarith only [hw0]
    unfold lowCentered
    simp only [halfMove,dif_pos h, Nat.cast_add,abs_of_nonpos hneg,Fin.val_mk]
    rw [abs_of_nonneg hpos]
    field_simp
    <;> ring
  · have hcast : (H:ℝ) ≤ ((w:ℕ):ℝ) := by exact_mod_cast (Nat.le_of_not_gt h)
    have hcast' : ((w:ℕ):ℝ)+1 ≤ 2*(H:ℝ) := by exact_mod_cast (by omega : (w:ℕ)+1≤2*H)
    have hpos : 0 ≤ ((w:ℕ):ℝ)-H+1/2 := by linarith
    have hneg : ((w:ℕ):ℝ) - H - H + 1/2 ≤ 0 := by linarith
    unfold lowCentered
    simp only [halfMove,dif_neg h,Fin.val_mk,Nat.cast_sub (Nat.le_of_not_gt h),abs_of_nonneg hpos]
    rw [abs_of_nonpos hneg]
    field_simp
    <;> ring

theorem lowCentered_bound (H : ℕ) (hH : 0 < H) (w : Fin (H*2)) :
    |lowCentered H w| ≤ 1/4 := by
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hw : ((w:ℕ):ℝ) + 1 ≤ 2*(H:ℝ) := by
    exact_mod_cast (by have := w.isLt; omega : (w:ℕ)+1≤2*H)
  have hw0 : (0:ℝ) ≤ ((w:ℕ):ℝ) := by positivity
  have ha : |((w:ℕ):ℝ)-H+1/2| ≤ H := by
    apply abs_le.mpr
    constructor <;> linarith
  have hu : |((w:ℕ):ℝ)-H+1/2|/(2*(H:ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(H:ℝ))).mpr
    linarith
  have hl : 0 ≤ |((w:ℕ):ℝ)-H+1/2|/(2*(H:ℝ)) := by positivity
  unfold lowCentered
  apply abs_le.mpr
  constructor <;> linarith

#print axioms lowCentered_neg
#print axioms lowCentered_bound
end OSP.Green25
