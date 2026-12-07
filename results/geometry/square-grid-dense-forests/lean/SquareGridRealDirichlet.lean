import SquareGridRealFull
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OSP.SquareGridReal

theorem reducedDirichlet_real : OSP.SquareGridShortNormals.ReducedDirichlet ℝ := by
  intro alpha N hN
  have hNt : (0 : ℕ) < N.toNat := by omega
  have hNco : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (le_of_lt hN)
  have hNr : (N.toNat : ℝ) = (N : ℝ) := by exact_mod_cast hNco
  obtain ⟨r, hr, hrN⟩ := Real.exists_rat_abs_sub_le_and_den_le alpha hNt
  have hd : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hg : Int.gcd r.num (r.den : ℤ) = 1 := by
    simpa [Int.gcd_def] using r.reduced
  let a := Int.gcdA r.num (r.den : ℤ)
  let b := Int.gcdB r.num (r.den : ℤ)
  have hab : r.num*a+(r.den : ℤ)*b=1 := by
    rw [← Int.gcd_eq_gcd_ab, hg]
    rfl
  have hn : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hN
  rw [hNr, Rat.cast_def, le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < (N : ℝ)+1) hd)] at hr
  have hid : (r.den : ℝ)*alpha-(r.num : ℝ) = (alpha-(r.num : ℝ)/(r.den : ℝ))*(r.den : ℝ) := by
    field_simp
  have habs : |(N : ℝ)*((r.den : ℝ)*alpha-(r.num : ℝ))| ≤ 1 := by
    rw [hid, abs_mul, abs_mul, abs_of_pos hn, abs_of_pos hd]
    calc
      _ = |alpha-(r.num : ℝ)/(r.den : ℝ)| *((N : ℝ)*(r.den : ℝ)) := by ring
      _ ≤ |alpha-(r.num : ℝ)/(r.den : ℝ)| *(((N : ℝ)+1)*(r.den : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd)
      _ ≤ 1 := hr
  refine ⟨r.num, r.den, a, b, ?_, ?_, hab, ?_, ?_⟩
  · exact_mod_cast r.pos
  · rw [← hNco]
    exact_mod_cast hrN
  · simpa only [Int.cast_natCast] using (abs_le.mp habs).1
  · simpa only [Int.cast_natCast] using (abs_le.mp habs).2

#print axioms reducedDirichlet_real

end OSP.SquareGridReal

namespace OSP.SquareGridReal

/-- The square-grid visibility theorem with reduced Dirichlet supplied by Mathlib. -/
theorem square_grid_visibility (t0 t1 t2 : ℝ × ℝ) :
    (∀ ε : ℝ, 0<ε → ε≤1/32 →
      (9/524288:ℝ)/ε^3<visibility false t0 t1 t2 ε ∧ visibility false t0 t1 t2 ε≤432/ε^3) ∧
    (∀ ε : ℝ, 0<ε → ε≤1/128 →
      (1/4194304:ℝ)/ε^2<visibility true t0 t1 t2 ε ∧ visibility true t0 t1 t2 ε≤125/ε^2) ∧
    (∀ ε : ℝ, 0<ε → ε≤1 → visibility true t0 t1 t2 ε≤125/ε^2) :=
  square_grid_visibility_full reducedDirichlet_real t0 t1 t2

#print axioms square_grid_visibility

end OSP.SquareGridReal
