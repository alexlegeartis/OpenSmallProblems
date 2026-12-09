import PaleyOptimize
namespace OSP.Paley

theorem pow_two_ge_fifth {m : ℕ} (hm : 32 ≤ m) : (m:ℝ)^5 ≤ (2:ℝ)^m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmr : (32:ℝ) ≤ m := by exact_mod_cast hm
    have h₁ : (m:ℝ)+1 ≤ (33/32:ℝ)*m := by linarith
    have h₂ := pow_le_pow_left₀ (show 0 ≤ (m:ℝ)+1 by positivity) h₁ 5
    have h₃ : (33/32:ℝ)^5 ≤ 2 := by norm_num
    rw [mul_pow] at h₂
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ (2:ℝ) m]
    calc
      _ ≤ (33/32:ℝ)^5*(m:ℝ)^5 := h₂
      _ ≤ 2*(m:ℝ)^5 := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)

theorem middle_geometric {a : ℝ} {L : ℕ}
    (_ha : 0 ≤ a) (hL : 32 ≤ L) (hLa : 2 ≤ (L:ℝ)^2*a) :
    (L:ℝ)*(1/2)^L ≤ a^2/2 := by
  have hLp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hP := pow_two_ge_fifth hL
  have hPa : 0 ≤ (L:ℝ)^2*a := by positivity
  have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hLa 2
  have hh : (L:ℝ) ≤ (a^2/2)*(L:ℝ)^5 := by
    have hf : (4:ℝ) ≤ (L:ℝ)^4*a^2 := by
      convert hq using 1 <;> first | rfl | ring
    have hv := mul_le_mul_of_nonneg_right hf hLp.le
    nlinarith only [hv,hLp]
  rw [div_pow, one_pow, mul_one_div]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^L)).2
    (hh.trans (mul_le_mul_of_nonneg_left hP (by positivity)))

theorem budget_of_simple (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {L R C : ℕ} {E₂ E H : ℝ}
    (hL : 32 ≤ L) (hLa : 2 ≤ (L:ℝ)^2*primitiveDensity p)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (h₂E : E₂ ≤ E)
    (hmass : 2 ≤ (p:ℝ)*(primitiveDensity p)^2)
    (hEB : (L:ℝ)*E ≤ (p:ℝ)*(primitiveDensity p)^2/64)
    (hMB : H*(R:ℝ)^2 ≤ (p:ℝ)*(primitiveDensity p)^2/2)
    (hCB : (C:ℝ)*((p:ℝ)*(1/2)^R+H*R) ≤ (p:ℝ)*(primitiveDensity p)^2) :
    Budget p L R C E₂ E H := by
  have h₃ : 3*E ≤ (L:ℝ)*E := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 3 ≤ L by omega)) hE
  have hM := mul_le_mul_of_nonneg_left
    (middle_geometric (primitiveDensity_pos_le p hp).1.le hL hLa) (by positivity : 0 ≤ (p:ℝ))
  refine ⟨by omega,hE,hH,?_,?_,hEB,?_,hCB⟩
  · linarith
  · linarith
  · linarith
#print axioms budget_of_simple
end OSP.Paley
