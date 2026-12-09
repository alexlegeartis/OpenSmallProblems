import Green25Palette
import Mathlib.Algebra.Order.Floor.Semiring

namespace OSP.Green25

theorem fifth_floor_bounds (F : ℝ) (hF : 2≤F) :
    let m := ⌊F⌋₊
    2 ≤ m ∧ (m:ℝ) ≤ F ∧ F ≤ 2*(m:ℝ) := by
  dsimp only
  have hn : 0 ≤ F := by linarith
  have hm : (2:ℕ) ≤ ⌊F⌋₊ := (Nat.le_floor_iff hn).2 (by exact_mod_cast hF)
  have hmc : (2:ℝ) ≤ (⌊F⌋₊:ℕ) := by exact_mod_cast hm
  have hu : F < (⌊F⌋₊:ℕ)+1 := Nat.lt_floor_add_one _
  exact ⟨hm,Nat.floor_le hn,by linarith⟩

theorem division_scale_bounds (b m : ℕ) (hm : 0<m) (h : m*m≤b) :
    let d := b/m
    m ≤ d ∧ (m:ℝ)*(d:ℝ) ≤ (b:ℝ) ∧ (b:ℝ) ≤ 2*(m:ℝ)*(d:ℝ) := by
  dsimp only
  let d := b/m
  have hmd : m≤d := (Nat.le_div_iff_mul_le hm).2 h
  have hd : 0<d := hm.trans_le hmd
  have he : m*d+b%m=b := Nat.div_add_mod _ _
  have hr : b%m<m := Nat.mod_lt _ hm
  have hx : m≤m*d := by simpa using Nat.mul_le_mul_left m (show 1≤d from hd)
  have hy : m*d ≤ b := by omega
  have hz : b ≤ 2*(m*d) := by omega
  exact ⟨hmd,by exact_mod_cast hy,by exact_mod_cast (show b≤2*m*d by simpa [mul_assoc] using hz)⟩

#print axioms fifth_floor_bounds
#print axioms division_scale_bounds
end OSP.Green25
