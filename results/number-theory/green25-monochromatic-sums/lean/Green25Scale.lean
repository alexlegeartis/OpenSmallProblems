import Green25Parameters

namespace OSP.Green25

theorem fourth_root_pow4 (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

theorem admissible_cutoffs (d u : ℝ) (hd : 0 < d) (hu : 0 ≤ u) (hud : u ≤ d) :
    let δ := Real.sqrt (Real.sqrt (u/d))
    δ ≤ 1 ∧ u ≤ δ * d := by
  dsimp only
  let δ := Real.sqrt (Real.sqrt (u/d))
  change δ ≤ 1 ∧ u ≤ δ * d
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have h4 : δ^4 = u/d := fourth_root_pow4 _ (by positivity)
  have hpow : δ^4 ≤ 1 := h4 ▸ (div_le_one hd).2 hud
  have hδ1 : δ ≤ 1 := by
    by_contra! h
    have h' : (1 : ℝ)^4 < δ^4 := pow_lt_pow_left₀ h zero_le_one (by decide)
    norm_num at h'
    linarith
  have hp : δ^4 ≤ δ := by
    have h3 : δ^3 ≤ (1 : ℝ)^3 := pow_le_pow_left₀ hδ hδ1 _
    have hh := mul_le_mul_of_nonneg_left h3 hδ
    simpa [pow_succ', mul_comm] using hh
  exact ⟨hδ1, (div_le_iff₀ hd).mp (h4 ▸ hp)⟩

theorem rounded_fifth_power_scale (b u l F m d : ℝ)
    (hu : 0 < u) (hl : 0 < l) (hF : 0 < F) (hm : 0 < m) (hd : 0 < d)
    (hscale : F^5 * u * l^4 = b)
    (hmF : m ≤ F) (hFm : F ≤ 2*m)
    (hdlo : b ≤ 2*m*d) (hdhi : m*d ≤ b) :
    (Real.sqrt (Real.sqrt (u/d)))*m*l ≤ 2 ∧ d ≤ 2*b/F := by
  have hm5 := pow_le_pow_left₀ hm.le hmF 5
  have hm5' : m^5 * u * l^4 ≤ b := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm5 hu.le) (by positivity)
  have hmm : m * (m^4*u*l^4) ≤ m * (2*d) := by
    calc
      m * (m^4*u*l^4) = m^5*u*l^4 := by ring
      _ ≤ b := hm5'
      _ ≤ m * (2*d) := by linarith [hdlo]
  have h1 : m^4*u*l^4 ≤ 2*d := le_of_mul_le_mul_left hmm hm
  have h4 := fourth_root_pow4 (u/d) (by positivity)
  have h2 : (Real.sqrt (Real.sqrt (u/d))*m*l)^4 ≤ 2 := by
    rw [mul_pow, mul_pow, h4]
    calc
      (u/d)*m^4*l^4 = (m^4*u*l^4)/d := by ring
      _ ≤ 2 := (div_le_iff₀ hd).2 h1
  constructor
  · by_contra! h
    have hp : (2:ℝ)^4 < (Real.sqrt (Real.sqrt (u/d))*m*l)^4 :=
      pow_lt_pow_left₀ h (by norm_num) (by decide)
    norm_num at hp
    linarith
  · apply (le_div_iff₀ hF).2
    calc
      d*F ≤ d*(2*m) := mul_le_mul_of_nonneg_left hFm hd.le
      _ = 2*(m*d) := by ring
      _ ≤ 2*b := by linarith
#print axioms rounded_fifth_power_scale
#print axioms admissible_cutoffs
end OSP.Green25
