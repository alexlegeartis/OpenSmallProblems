import BorsukEightWidthAssembly

namespace BorsukEightWidthPatterns

theorem energy_nonneg (x y t : ℝ) : 0 ≤ energy x y t := by
  unfold energy
  nlinarith only [sq_nonneg x, sq_nonneg y, sq_nonneg t, sq_nonneg (x-y),
    sq_nonneg (x-t), sq_nonneg (y-t)]

theorem energy_affine_le {v x y t a b c : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    energy (x+v*a) (y+v*b) (t+v*c) ≤
      (1-v)*energy x y t + v*energy (x+a) (y+b) (t+c) := by
  have he : (1-v)*energy x y t + v*energy (x+a) (y+b) (t+c) -
      energy (x+v*a) (y+v*b) (t+v*c) = v*(1-v)*energy a b c := by
    unfold energy
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hv')) (energy_nonneg a b c))

theorem energy_affine_lt_of_endpoints {v x y t a b c B : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h₀ : energy x y t < B) (h₁ : energy (x+a) (y+b) (t+c) < B) :
    energy (x+v*a) (y+v*b) (t+v*c) < B := by
  have hu := energy_affine_le (x := x) (y := y) (t := t) (a := a) (b := b) (c := c) hv hv'
  by_cases hz : v = 0
  · simpa [hz] using h₀
  · have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
    have ha := mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.mpr hv')
    have hb := mul_lt_mul_of_pos_left h₁ hp
    linarith only [hu,ha,hb]

theorem energy_same_le_distinct {u S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V) :
    energy (-u+S-V) (-u) (-u) ≤ energy (-u+S) (-u-V) (-u) := by
  have h : energy (-u+S) (-u-V) (-u) - energy (-u+S-V) (-u) (-u) = 4*S*V := by
    unfold energy
    ring
  exact sub_nonneg.mp (h ▸ mul_nonneg (mul_nonneg (by norm_num) hS) hV)

#print axioms energy_affine_lt_of_endpoints
#print axioms energy_same_le_distinct

end BorsukEightWidthPatterns
