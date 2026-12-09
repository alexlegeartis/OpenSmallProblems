import Green25Scale

open scoped BigOperators
namespace OSP.Green25

theorem succ_le_pow_two_aux (t : ℕ) : t+1 ≤ 2^t := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [pow_succ]; omega

theorem log_binomial_palette (d t : ℕ) (hd : 2 ≤ d) :
    Real.log ((1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j : ℕ) : ℝ)
      ≤ 2*(t:ℝ)*Real.log (d:ℝ) := by
  let S : ℕ := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
  have hS : 0 < S := by dsimp [S]; omega
  have hdp : 0 < d := by omega
  have hp : t+1 ≤ d^t := (succ_le_pow_two_aux _).trans (Nat.pow_le_pow_left hd _)
  have hbound : S ≤ (d^t)^2 := by
    calc
      S ≤ (t+1)*d^t := binomial_palette_bound d t hdp
      _ ≤ d^t*d^t := Nat.mul_le_mul_right _ hp
      _ = (d^t)^2 := by rw [pow_two]
  have hr : (S:ℝ) ≤ ((d:ℝ)^t)^2 := by exact_mod_cast hbound
  have hS' : (0:ℝ)<S := by exact_mod_cast hS
  calc
    Real.log (S:ℝ) ≤ Real.log (((d:ℝ)^t)^2) := Real.log_le_log hS' hr
    _ = 2 * (t:ℝ)*Real.log (d:ℝ) := by rw [Real.log_pow,Real.log_pow]; push_cast; ring

theorem log_palette_scale (δ m d l t : ℝ) (hδ : 0≤δ) (hm : 0≤m) (hd : 1≤d)
    (hl : Real.log d ≤ l) (ht : t ≤ 20*δ*d) (ht0 : 0≤t)
    (hscale : δ*m*l ≤ 2) :
    m*(2*t*Real.log d) ≤ 80*d := by
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd
  have hl0 : 0 ≤ l := hlog.trans hl
  calc
    m*(2*t*Real.log d) ≤ m*(2*t*l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) hm
    _ ≤ m*(2*(20*δ*d)*l) := mul_le_mul_of_nonneg_left
       (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hl0) hm
    _ = 40*d*(δ*m*l) := by ring
    _ ≤ 40*d*2 := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = 80*d := by ring

#print axioms log_binomial_palette
#print axioms log_palette_scale
end OSP.Green25
