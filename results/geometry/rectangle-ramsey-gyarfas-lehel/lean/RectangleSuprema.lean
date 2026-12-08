import RectangleRatios
import Mathlib.Data.ENNReal.Real
namespace OSP.Rectangle
noncomputable section

def fracRatio {ι : Type} [Fintype ι] (F : ι → Rect) : ℝ :=
  fractional F / (alpha F:ℝ)

def prodRatio {ι : Type} [Fintype ι] (F : ι → Rect) : ℝ :=
  (Fintype.card ι:ℝ) / ((alpha F:ℝ)*(omega F:ℝ))

def diagRatio {ι : Type} [Fintype ι] (F : ι → Rect) : ℝ :=
  (Fintype.card ι:ℝ) / (max (alpha F:ℝ) (omega F:ℝ))^2

def rangeOfRatios (r : ∀ {ι : Type} [Fintype ι], (ι → Rect) → ℝ) :
    Set ENNReal :=
  {x | ∃ (ι : Type) (f : Fintype ι) (_ : Nonempty ι) (F : ι → Rect),
      Function.Injective F ∧ x = ENNReal.ofReal (@r ι f F)}

theorem ratioSup_le (r : ∀ {ι : Type} [Fintype ι], (ι → Rect) → ℝ) {g : ℝ}
    (hg : 0 ≤ g) :
    sSup (rangeOfRatios r) ≤ ENNReal.ofReal g ↔
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F → r F ≤ g := by
  classical
  rw [sSup_le_iff]
  constructor
  · intro h ι f n F hF
    have h' := h _ ⟨ι,f,n,F,hF,rfl⟩
    exact (ENNReal.ofReal_le_ofReal_iff hg).1 h'
  · rintro h _ ⟨ι,f,n,F,hF,rfl⟩
    exact ENNReal.ofReal_le_ofReal (@h ι f n F hF)

theorem fracSup_le {g : ℝ} (hg : 0 ≤ g) :
    sSup (rangeOfRatios @fracRatio) ≤ ENNReal.ofReal g ↔ FractionalBound g := by
  rw [ratioSup_le @fracRatio hg]
  constructor <;> intro h ι _ _ F hF
  · exact (div_le_iff₀ (by exact_mod_cast alpha_pos F)).1 (h F hF)
  · exact (div_le_iff₀ (by exact_mod_cast alpha_pos F)).2 (h F hF)

theorem prodSup_le {g : ℝ} (hg : 0 ≤ g) :
    sSup (rangeOfRatios @prodRatio) ≤ ENNReal.ofReal g ↔ ProductBound g := by
  rw [ratioSup_le @prodRatio hg]
  constructor <;> intro h ι _ _ F hF <;>
    have ha : (0:ℝ) < alpha F := by exact_mod_cast alpha_pos F
  · have hw : (0:ℝ) < omega F := by exact_mod_cast omega_pos F
    simpa [mul_assoc] using (div_le_iff₀ (mul_pos ha hw)).1 (h F hF)
  · have hw : (0:ℝ) < omega F := by exact_mod_cast omega_pos F
    apply (div_le_iff₀ (mul_pos ha hw)).2
    simpa [mul_assoc] using h F hF

theorem diagSup_le {g : ℝ} (hg : 0 ≤ g) :
    sSup (rangeOfRatios @diagRatio) ≤ ENNReal.ofReal g ↔ DiagonalBound g := by
  rw [ratioSup_le @diagRatio hg]
  constructor <;> intro h ι _ _ F hF <;>
    have ha : (0:ℝ) < alpha F := by exact_mod_cast alpha_pos F
  · exact (div_le_iff₀ (sq_pos_of_pos (ha.trans_le (le_max_left ..)))).1 (h F hF)
  · exact (div_le_iff₀ (sq_pos_of_pos (ha.trans_le (le_max_left ..)))).2 (h F hF)

private theorem eq_of_same_finite_upper_bounds {x y : ENNReal}
    (h : ∀ g : ℝ, 0 ≤ g → (x ≤ ENNReal.ofReal g ↔ y ≤ ENNReal.ofReal g)) : x = y := by
  apply le_antisymm
  · by_cases hy : y = ⊤
    · simp [hy]
    · rw [← ENNReal.ofReal_toReal hy]
      apply (h _ ENNReal.toReal_nonneg).2
      rw [ENNReal.ofReal_toReal hy]
  · by_cases hx : x = ⊤
    · simp [hx]
    · rw [← ENNReal.ofReal_toReal hx]
      apply (h _ ENNReal.toReal_nonneg).1
      rw [ENNReal.ofReal_toReal hx]

theorem three_equal_extended_suprema :
    sSup (rangeOfRatios @fracRatio) = sSup (rangeOfRatios @prodRatio) ∧
    sSup (rangeOfRatios @prodRatio) = sSup (rangeOfRatios @diagRatio) := by
  constructor <;> apply eq_of_same_finite_upper_bounds <;> intro g hg
  · rw [fracSup_le hg, prodSup_le hg]
    exact (three_equivalent_bounds hg).2.symm
  · rw [prodSup_le hg, diagSup_le hg]
    exact (three_equivalent_bounds hg).1.symm

#print axioms three_equal_extended_suprema
end
end OSP.Rectangle
