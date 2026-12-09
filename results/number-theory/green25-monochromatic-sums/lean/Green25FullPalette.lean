import Green25LogCutoffs

open scoped BigOperators
namespace OSP.Green25

theorem full_palette_log (J : Finset ℕ) (L r d m t : ℕ) (δ l : ℝ)
    (hJ0 : 0<J.card) (hJ : J.card≤L) (hd : 2≤d) (hr : r≤d)
    (hl : Real.log (d:ℝ)≤l) (hL : Real.log (L:ℝ)≤2*(d:ℝ))
    (hδ : 0≤δ) (ht : (t:ℝ)≤20*δ*d) (hsc : δ*(m:ℝ)*l≤2) :
    let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
    Real.log (Fintype.card (CompoundPalette J (2^r) d m S):ℝ)≤84*(d:ℝ) := by
  dsimp only
  let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
  change Real.log (Fintype.card (CompoundPalette J (2^r) d m S):ℝ)≤84*(d:ℝ)
  have hS : 1≤S := by dsimp [S]; omega
  have hS1 : (1:ℝ)≤(S:ℝ) := by exact_mod_cast hS
  have hjR : (0:ℝ)<(J.card:ℝ) := by exact_mod_cast hJ0
  have hJ' := Real.log_le_log hjR (show (J.card:ℝ)≤(L:ℝ) by exact_mod_cast hJ)
  have hls : Real.log (S:ℝ) ≤ 2*(t:ℝ)*Real.log (d:ℝ) := log_binomial_palette d t hd
  have h0 : 0≤Real.log (S:ℝ) := Real.log_nonneg hS1
  have hm : ((m-1:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hr' : (r:ℝ)≤(d:ℝ) := by exact_mod_cast hr
  have hd' : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have ht0 : 0≤(t:ℝ) := by positivity
  have hscale := log_palette_scale δ (m:ℝ) (d:ℝ) l (t:ℝ) hδ (by positivity) hd' hl ht ht0 hsc
  have hTail : ((m-1:ℕ):ℝ)*Real.log (S:ℝ)≤80*(d:ℝ) :=
    ((mul_le_mul_of_nonneg_right hm h0).trans (mul_le_mul_of_nonneg_left hls (by positivity))).trans hscale
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hr2 : (r:ℝ)*Real.log 2 ≤ (d:ℝ) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by simpa)
  have hd2 : (d:ℝ)*Real.log 2 ≤ (d:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left h2 (show 0≤(d:ℝ) by positivity)
  rw [compoundPalette_card]
  push_cast
  rw [Real.log_mul,Real.log_mul,Real.log_mul,Real.log_pow,Real.log_pow,Real.log_pow]
  · linarith
  all_goals positivity

#print axioms full_palette_log
end OSP.Green25
