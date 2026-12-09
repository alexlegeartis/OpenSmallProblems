import Green25ActualScale
import Green25BinaryScale

namespace OSP.Green25

theorem actual_log_cutoffs (b m v beta : ℝ)
    (hb : 2≤b) (hm : 1≤m) (hmb : m≤b) (hbeta : 0≤beta)
    (hv : v≤b^beta) :
    let u := 16*(b^beta+Real.log b)
    1≤u ∧ Real.log (4*m)≤u ∧ v+Real.log (400*(b+1)*m)≤u := by
  dsimp only
  have hb0 : 0<b := by linarith
  have hb1 : 1≤b := by linarith
  have hlog : 0≤Real.log b := Real.log_nonneg hb1
  have hp : 1≤b^beta := Real.one_le_rpow hb1 hbeta
  have h400 : 400≤b^9 := (by norm_num : (400:ℝ)≤(2:ℝ)^9).trans
    (pow_le_pow_left₀ (by norm_num) hb _)
  have h4 : 4≤b^2 := by nlinarith [mul_le_mul_of_nonneg_right hb hb0.le]
  have hL : b+1≤b^2 := by nlinarith [mul_le_mul_of_nonneg_right hb hb0.le]
  have h1 : 4*m≤b^3 := by
    calc
      4*m ≤ b^2*b := mul_le_mul h4 hmb (by positivity) (by positivity)
      _ = b^3 := by ring
  have h2 : 400*(b+1)*m≤b^12 := by
    calc
      400*(b+1)*m ≤ b^9*b^2*b :=
        mul_le_mul (mul_le_mul h400 hL (by positivity) (by positivity))
          hmb (by positivity) (by positivity)
      _ = b^12 := by ring
  have hl1 := Real.log_le_log (show 0<4*m by positivity) h1
  have hl2 := Real.log_le_log (show 0<400*(b+1)*m by positivity) h2
  rw [Real.log_pow] at hl1 hl2
  norm_num at hl1 hl2
  exact ⟨by linarith,by linarith,by linarith⟩

theorem log_input_to_power_bound (N : ℕ) (hN : 1<N) (β : ℝ) (hβ : 0≤β) :
    Real.log (N:ℝ)^β ≤ (Nat.clog 2 N:ℝ)^β := by
  have h0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hb := (binary_scale_logs N hN).1
  apply Real.rpow_le_rpow h0 _ hβ
  exact hb.trans (by
    have h := mul_le_mul_of_nonneg_left h2 (show 0≤(Nat.clog 2 N:ℝ) by positivity)
    simpa using h)

#print axioms actual_log_cutoffs
#print axioms log_input_to_power_bound
end OSP.Green25
