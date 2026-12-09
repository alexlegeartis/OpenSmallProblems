import BorsukEightEnergyCorners

namespace BorsukEightCoarseGrid

def qLo (i : Nat) : ℚ := (855 + 16*(i : ℚ))/10000
def qHi (i : Nat) : ℚ := min (qLo (i+1)) (1/8)
def pLo (j : Nat) : ℚ := (1250 + 16*(j : ℚ))/10000
def pHi (j : Nat) : ℚ := min (pLo (j+1)) (1081/8000)
def ellMax : ℚ := 1081/8000

private theorem grid_cover {x a b : ℝ} {m : ℕ} (h₀ : a ≤ x) (h₁ : x ≤ b)
    (h₂ : b < a + (m : ℝ)/625) :
    ∃ i : Fin m, a + (i.val : ℝ)/625 ≤ x ∧
      x ≤ min (a + ((i.val+1 : ℕ) : ℝ)/625) b := by
  let y := 625*(x-a)
  have hy₀ : 0 ≤ y := by dsimp [y]; linarith
  have hy₁ : y < (m : ℝ) := by dsimp [y]; linarith
  have hz₀ : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy₀
  have hz₁ : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hz₂ : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  let k := ⌊y⌋.toNat
  have hkz : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hz₀
  have hkr : (k : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast hkz
  have hk : k < m := by exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
  refine ⟨⟨k,hk⟩, ?_, le_min ?_ h₁⟩
  · dsimp [y] at hz₁
    change a + (k : ℝ)/625 ≤ x
    linarith
  · dsimp [y] at hz₂
    change x ≤ a + ((k+1 : ℕ) : ℝ)/625
    push_cast
    linarith

theorem q_cover {q : ℝ} (h₀ : 171/2000 ≤ q) (h₁ : q ≤ 1/8) :
    ∃ i : Fin 25, (qLo i : ℝ) ≤ q ∧ q ≤ (qHi i : ℝ) := by
  obtain ⟨i,hL,hU⟩ := grid_cover h₀ h₁ (m := 25) (by norm_num)
  refine ⟨i, ?_, ?_⟩
  · simp only [qLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    linarith
  · rw [show (qHi i : ℝ) = min ((qLo (i.val+1) : ℚ) : ℝ) (1/8) by
      unfold qHi
      push_cast
      rfl]
    refine le_min ?_ h₁
    have h := le_trans hU (min_le_left _ _)
    push_cast at h
    simp only [qLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    linarith

theorem p_cover {p : ℝ} (h₀ : 1/8 ≤ p) (h₁ : p ≤ 1081/8000) :
    ∃ j : Fin 7, (pLo j : ℝ) ≤ p ∧ p ≤ (pHi j : ℝ) := by
  obtain ⟨j,hL,hU⟩ := grid_cover h₀ h₁ (m := 7) (by norm_num)
  refine ⟨j, ?_, ?_⟩
  · simp only [pLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    linarith
  · rw [show (pHi j : ℝ) = min ((pLo (j.val+1) : ℚ) : ℝ) (1081/8000) by
      unfold pHi
      push_cast
      rfl]
    refine le_min ?_ h₁
    have h := le_trans hU (min_le_left _ _)
    push_cast at h
    simp only [pLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    linarith

#print axioms q_cover
#print axioms p_cover

end BorsukEightCoarseGrid
