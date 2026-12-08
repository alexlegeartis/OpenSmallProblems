import BarkerTangentBase

namespace OSP.Barker

theorem tangent_polar {r : ℝ} (hr : 0 < r) (x t : ℝ) :
    onTangent r x t =
      ((r / Real.cos (Real.arctan (t/r)) : ℝ) : ℂ) * direction (x + Real.arctan (t/r)) := by
  let a := Real.arctan (t/r)
  change direction x * _ = ((r / Real.cos a : ℝ) : ℂ) * direction (x+a)
  rw [direction_add]
  have hcos : Real.cos a ≠ 0 := (Real.cos_arctan_pos (t/r)).ne'
  have htan : Real.sin a / Real.cos a = t/r := by
    rw [← Real.tan_eq_sin_div_cos,Real.tan_arctan]
  have hin : (r : ℂ) + (t : ℂ) * Complex.I =
        ((r / Real.cos a : ℝ) : ℂ) * direction a := by
    rw [direction,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact (div_mul_cancel₀ r hcos).symm
    · simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub]
      have hh := (div_eq_div_iff hcos hr.ne').mp htan
      symm
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff hcos).mpr
      linear_combination hh
  rw [hin]
  ring

theorem tangent_polar_radius_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < r/Real.cos (Real.arctan (t/r)) :=
  div_pos hr (Real.cos_arctan_pos _)

theorem boundary_equal_on_same_ray {K : Set ℂ} (hconv : Convex ℝ K)
    (h0 : (0 : ℂ) ∈ interior K) {u : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haK : a • u ∈ K) (hbK : b • u ∈ K)
    (haI : a • u ∉ interior K) (hbI : b • u ∉ interior K) : a = b := by
  rcases lt_trichotomy a b with hl|he|hl
  · exfalso
    apply haI
    have hp : 0 ≤ a/b := (div_pos ha hb).le
    have hq : 0 < 1-a/b := by rw [sub_pos, div_lt_one hb]; exact hl
    have h := hconv.combo_interior_self_mem_interior h0 hbK hq hp (by ring : (1-a/b)+a/b=1)
    have he : a/b * b = a := div_mul_cancel₀ _ hb.ne'
    rw [smul_zero,zero_add,smul_smul,he] at h
    exact h
  · exact he
  · exfalso
    apply hbI
    have hp : 0 ≤ b/a := (div_pos hb ha).le
    have hq : 0 < 1-b/a := by rw [sub_pos, div_lt_one ha]; exact hl
    have h := hconv.combo_interior_self_mem_interior h0 haK hq hp (by ring : (1-b/a)+b/a=1)
    have he : b/a * a = b := div_mul_cancel₀ _ ha.ne'
    rw [smul_zero,zero_add,smul_smul,he] at h
    exact h

#print axioms OSP.Barker.tangent_polar
#print axioms OSP.Barker.boundary_equal_on_same_ray
end OSP.Barker
