import Green25ChosenParameters

open Filter
open scoped Topology
namespace OSP.Green25

theorem real_log_scale_comp (b x β : ℝ) (hb : 2≤b) (hx : 2≤x) (hbx : b≤3*x)
    (hβ : 0≤β) (hβ1 : β≤1) :
    168*b^(4/5:ℝ)*(16*(b^β+Real.log b)*(Real.log b)^4)^(1/5:ℝ) ≤
      3024*x^(4/5:ℝ)*((x^β+Real.log x)*(Real.log x)^4)^(1/5:ℝ) := by
  have hb0 : 0<b := by linarith
  have hx0 : 0<x := by linarith
  have hlogb : 0≤Real.log b := Real.log_nonneg (by linarith)
  have hlogx : 0≤Real.log x := Real.log_nonneg (by linarith)
  have hbxx : b ≤ x^3 := by
    calc
      b ≤ 3*x := hbx
      _ ≤ x^2*x := by
        have h : 3≤x^2 := by nlinarith [mul_le_mul_of_nonneg_right hx hx0.le]
        exact mul_le_mul_of_nonneg_right h hx0.le
      _ = x^3 := by ring
  have hlog : Real.log b ≤ 3*Real.log x := by
    have h := Real.log_le_log hb0 hbxx
    rwa [Real.log_pow] at h
  have hr (a : ℝ) (ha : 0≤a) (ha' : a≤1) : b^a≤3*x^a := by
    calc
      b^a ≤ (3*x)^a := Real.rpow_le_rpow hb0.le hbx ha
      _ = (3:ℝ)^a*x^a := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ ((3:ℝ)^1)*x^a := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha') (by positivity)
      _ = _ := by norm_num
  have hbig : 16*(b^β+Real.log b)*(Real.log b)^4 ≤
      (6:ℝ)^5*((x^β+Real.log x)*(Real.log x)^4) := by
    calc
      16*(b^β+Real.log b)*(Real.log b)^4 ≤ 16*(3*(x^β+Real.log x))*(3*Real.log x)^4 := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [hr β hβ hβ1]
        · exact pow_le_pow_left₀ hlogb hlog 4
        · positivity
        · positivity
      _ ≤ _ := by
        have h : 0≤(x^β+Real.log x)*(Real.log x)^4 := by positivity
        nlinarith
  let A := (x^β+Real.log x)*(Real.log x)^4
  have hA : 0≤A := by dsimp [A]; positivity
  have hbase := hr (4/5) (by norm_num) (by norm_num)
  have hpower : (16*(b^β+Real.log b)*(Real.log b)^4)^(1/5:ℝ) ≤ 6*A^(1/5:ℝ) := by
    calc
      _ ≤ (((6:ℝ)^5)*A)^(1/5:ℝ) := Real.rpow_le_rpow (by positivity) hbig (by norm_num)
      _ = 6*A^(1/5:ℝ) := by
        rw [Real.mul_rpow (by positivity) hA,←Real.rpow_natCast_mul (by norm_num)]
        norm_num
  calc
    _ ≤ 168*(3*x^(4/5:ℝ))*(6*A^(1/5:ℝ)) := by gcongr
    _ = _ := by dsimp [A]; ring

theorem green25_multiscale_bounds (β : ℝ) (hβ : 0≤β) (hβ' : β<1) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, ∃ c : Fin N → Fin k,
      ((sameColorSums c).card:ℝ) ≤ (N:ℝ)/100 * Real.exp (-(Real.log (N:ℝ)^β)) ∧
      Real.log (k:ℝ) ≤ 3024*Real.log (N:ℝ)^(4/5:ℝ)*
        ((Real.log (N:ℝ)^β+Real.log (Real.log (N:ℝ)))*(Real.log (Real.log (N:ℝ)))^4)^(1/5:ℝ) := by
  have h₁ := binary_scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))
  have h₂ := (Real.tendsto_log_atTop.comp binary_scale_tendsto).eventually (eventually_ge_atTop (1:ℝ))
  have h₃ := binary_scale_tendsto.eventually (asymptotic_fifth_base β 512 hβ hβ' (by norm_num))
  have h₄ := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [h₁,h₂,h₃,h₄,eventually_ge_atTop (2:ℕ)] with N hb hl hu hx hn
  have hn' : 1<N := by omega
  change (2:ℝ) ≤ Real.log (N:ℝ) at hx
  obtain ⟨k,c,hc,hpal⟩ := actual_multiscale_coloring N hn' β hβ (by exact_mod_cast hb) hl hu
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hpos : 0<Real.log 2 := by linarith
  have hz : Real.log (N:ℝ)/Real.log 2 ≤ 2*Real.log (N:ℝ) := by
    apply (div_le_iff₀ hpos).2
    have h := mul_le_mul_of_nonneg_left hlog2 (show 0≤2*Real.log (N:ℝ) by linarith)
    linarith
  have hbx : (Nat.clog 2 N:ℝ)≤3*Real.log (N:ℝ) := by
    linarith [(binary_scale_logs N hn').2]
  have hfx := real_log_scale_comp (Nat.clog 2 N:ℝ) (Real.log (N:ℝ)) β hb hx hbx hβ hβ'.le
  exact ⟨k,c,hc,hpal.trans hfx⟩

#print axioms green25_multiscale_bounds
end OSP.Green25
