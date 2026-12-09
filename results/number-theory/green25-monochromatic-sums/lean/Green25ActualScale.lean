import Green25AsymptoticBase

namespace OSP.Green25

theorem actual_real_scale (b u l : ℝ) (hu : 1≤u) (hl : 1≤l)
    (hb : 32*(u*l^4)≤b) :
    let F := (b/(u*l^4)) ^ (1/5:ℝ)
    2≤F ∧ F^5*u*l^4=b ∧ F^2≤b ∧ 2*F*u≤b ∧ 2*F*l≤b ∧
      b/F=b^(4/5:ℝ)*(u*l^4)^(1/5:ℝ) := by
  dsimp only
  let A := u*l^4
  let F := (b/A) ^ (1/5:ℝ)
  change 2≤F ∧ F^5*u*l^4=b ∧ F^2≤b ∧ 2*F*u≤b ∧ 2*F*l≤b ∧
    b/F=b^(4/5:ℝ)*A^(1/5:ℝ)
  have hu0 : 0<u := by linarith
  have hl0 : 0<l := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  have hb0 : 0<b := by change 32*A≤b at hb; linarith
  have hFifth : F^5=b/A := by
    dsimp [F]
    rw [← Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have hroot : 2≤F := by
    have hF0 : 0≤F := by dsimp [F]; positivity
    have hb' : 32≤b/A := (le_div_iff₀ hA).2 hb
    by_contra! hc
    have ho : F^5 < (2:ℝ)^5 := pow_lt_pow_left₀ hc hF0 (by decide)
    rw [hFifth] at ho
    norm_num at ho
    linarith
  have hscale : F^5*u*l^4=b := by
    rw [hFifth,mul_assoc]
    change b/A*A=b
    field_simp
  have huL : u≤u*l^4 := by
    have h : 1≤l^4 := one_le_pow₀ hl
    nlinarith [mul_le_mul_of_nonneg_left h hu0.le]
  have hlA : l≤u*l^4 := by
    have h : l^1≤l^4 := pow_le_pow_right₀ hl (by decide)
    simp only [pow_one] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hu (show 0≤l^4 by positivity)])
  have hA1 : 1≤A := hu.trans huL
  have hFF : F^2≤F^5 := pow_le_pow_right₀ (by linarith) (by decide)
  have htwo : 2*F≤F^5 := by
    have h : 2*F≤F^2 := by nlinarith [mul_le_mul_of_nonneg_right hroot (show 0≤F by linarith)]
    exact h.trans hFF
  refine ⟨hroot,hscale,?_,?_,?_,?_⟩
  · calc
      F^2 ≤ F^5 := hFF
      _ ≤ F^5*A := by nlinarith [mul_le_mul_of_nonneg_left hA1 (show 0≤F^5 by positivity)]
      _ = b := by simpa [A,mul_assoc] using hscale
  · calc
      2*F*u ≤ F^5*u := mul_le_mul_of_nonneg_right htwo hu0.le
      _ ≤ F^5*A := mul_le_mul_of_nonneg_left huL (by positivity)
      _ = b := by simpa [A,mul_assoc] using hscale
  · calc
      2*F*l ≤ F^5*l := mul_le_mul_of_nonneg_right htwo hl0.le
      _ ≤ F^5*A := mul_le_mul_of_nonneg_left hlA (by positivity)
      _ = b := by simpa [A,mul_assoc] using hscale
  · dsimp only [F]
    rw [Real.div_rpow hb0.le hA.le,div_div_eq_mul_div, div_eq_mul_inv]
    calc
      b * A^(1/5:ℝ) * (b^(1/5:ℝ))⁻¹ =
          (b/(b^(1/5:ℝ)))*A^(1/5:ℝ) := by rw [div_eq_mul_inv]; ring
      _ = b^(4/5:ℝ)*A^(1/5:ℝ) := by
        conv_lhs => lhs; lhs; rw [←Real.rpow_one b]
        rw [←Real.rpow_sub hb0]
        norm_num

#print axioms actual_real_scale
end OSP.Green25
