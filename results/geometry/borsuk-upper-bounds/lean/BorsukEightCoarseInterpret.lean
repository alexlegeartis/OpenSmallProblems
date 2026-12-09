import BorsukEightCoarseCheck
import BorsukEightEnergyCorners

namespace BorsukEightCoarseCheck

theorem endpointOK_rat {A V U u x y : ℚ}
    (h : endpointOK A V U u = true)
    (hx : (x,y) ∈ differences (A*u+V) V) :
    0 < 1 - energy (-u+x) (-u+y) (-u) ∧
      U < (1 - energy (-u+x) (-u+y) (-u)) *
            (1 - energy (-u+x) (-u+y) (-u)) := by
  simp only [endpointOK, List.all_eq_true, decide_eq_true_eq] at h
  exact h (x,y) hx

theorem endpointOK_real {A V U u x y : ℚ}
    (h : endpointOK A V U u = true) (hU : 0 ≤ U)
    (hx : (x,y) ∈ differences (A*u+V) V) :
    BorsukEightWidthPatterns.energy (-(u:ℝ)+x) (-(u:ℝ)+y) (-(u:ℝ)) <
      1 - Real.sqrt (U : ℝ) := by
  obtain ⟨hz,hz2⟩ := endpointOK_rat h hx
  let e : ℚ := energy (-u+x) (-u+y) (-u)
  have hcast : (e : ℝ) = BorsukEightWidthPatterns.energy (-(u:ℝ)+x) (-(u:ℝ)+y) (-(u:ℝ)) := by
    unfold e energy BorsukEightWidthPatterns.energy
    push_cast
    ring
  have h₁ : 0 < 1 - (e : ℝ) := by exact_mod_cast hz
  have h₂ : (U : ℝ) < (1-(e : ℝ))^2 := by
    rw [pow_two]
    exact_mod_cast hz2
  have hs : Real.sqrt (U : ℝ) < 1 - (e : ℝ) := by
    exact (Real.sqrt_lt (by exact_mod_cast hU) h₁.le).2 h₂
  linarith

theorem endpoints_from_box {i j : ℕ} (h : boxOK i j = true) (hu : usable i j = true) :
    endpointOK (aMax i j) (vMax i j) (uMax i j) 0 = true ∧
    endpointOK (aMax i j) (vMax i j) (uMax i j) (557/10000) = true := by
  simpa [boxOK, hu] using h

#print axioms endpointOK_real
#print axioms endpoints_from_box
end BorsukEightCoarseCheck
