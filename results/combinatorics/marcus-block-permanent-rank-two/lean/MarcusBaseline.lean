import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace OSP.MarcusBaseline
noncomputable section

def e0 : ℝ := 2719/1000
def fac (n : ℕ) : ℝ := n.factorial
def base (m k : ℕ) : ℝ := fac (m*k+1) / (fac m*(fac k)^m*e0^(m*k))

theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem e0_pos : 0 < e0 := by norm_num [e0]
theorem base_pos (m k : ℕ) : 0 < base m k := by
  unfold base
  positivity [fac_pos m,fac_pos k,fac_pos (m*k+1),e0_pos]

theorem fac_succ (n : ℕ) : fac (n+1) = ((n:ℝ)+1)*fac n := by
  unfold fac
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem fac_block (n l : ℕ) :
    fac (n+l) = fac n * ∏ j ∈ Finset.range l, ((n:ℝ)+j+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show n+(l+1)=n+l+1 by omega, fac_succ, ih, Finset.prod_range_succ]
    push_cast
    ring

theorem fac_block_ge (n l : ℕ) (u : ℝ) (hu : 0 ≤ u) (hle : u ≤ (n:ℝ)+1) :
    fac n*u^l ≤ fac (n+l) := by
  have H : (∏ _j ∈ Finset.range l, u) = u^l := by simp
  rw [fac_block, ← H]
  apply mul_le_mul_of_nonneg_left _ (fac_pos n).le
  apply Finset.prod_le_prod
  · intro j hj
    exact hu
  · intro j hj
    have hj0 : (0:ℝ) ≤ j := by positivity
    linarith

theorem base_k_step {m k : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) :
    base m k ≤ base m (k+1) := by
  have hh : 3*(k+1) ≤ m*k+2 := by nlinarith
  have hhR : (3:ℝ)*(k+1) ≤ (m:ℝ)*k+2 := by exact_mod_cast hh
  have hu : e0*((k:ℝ)+1) ≤ (m*k+1:ℕ)+1 := by
    push_cast
    have h0 : e0 ≤ 3 := by norm_num [e0]
    have h1 : (0:ℝ) ≤ (k:ℝ)+1 := by positivity
    nlinarith only [hhR,mul_le_mul_of_nonneg_right h0 h1]
  have h := fac_block_ge (m*k+1) m (e0*((k:ℝ)+1)) (by positivity [e0_pos]) hu
  have den : 0 < fac m*(fac k)^m*e0^(m*k) := by positivity [fac_pos m,fac_pos k,e0_pos]
  have hden : 0 < (e0*((k:ℝ)+1))^m := by positivity [e0_pos]
  unfold base
  rw [show m*(k+1)+1=(m*k+1)+m by ring, show m*(k+1)=m*k+m by ring,
      pow_add, fac_succ k, mul_pow]
  have he : fac m * (((k:ℝ)+1)^m*(fac k)^m)*(e0^(m*k)*e0^m) =
    (fac m*(fac k)^m*e0^(m*k))*((e0*((k:ℝ)+1))^m) := by rw [mul_pow]; ring
  rw [he, div_le_div_iff₀ den (mul_pos den hden)]
  nlinarith only [mul_le_mul_of_nonneg_right h den.le]

theorem base_four_three : 1 ≤ base 4 3 := by
  norm_num [base, e0, fac, Nat.factorial]

theorem base_seven_two : 1 ≤ base 7 2 := by
  norm_num [base, e0, fac, Nat.factorial]

theorem base_m_step_two {m : ℕ} (hm : 4 ≤ m) : base m 2 ≤ base (m+1) 2 := by
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  let u : ℝ := 2*(m+1)
  have hp : (0:ℝ) ≤ (m:ℝ)+1 := by positivity
  have hu : 0 ≤ u := by positivity
  have hU : u ≤ (m*2+1:ℕ)+1 := by push_cast; dsimp [u]; ring_nf; exact le_rfl
  have h := fac_block_ge (m*2+1) 2 u hu hU
  have he2 : e0^2 ≤ 9 := by norm_num [e0]
  have hb : ((m:ℝ)+1)*fac 2*e0^2 ≤ u^2 := by
    norm_num [fac, Nat.factorial]
    dsimp [u]
    nlinarith only [mul_le_mul_of_nonneg_right he2 hp, mul_nonneg (by linarith : 0 ≤ (m:ℝ)-4) hp, hp]
  have hN := (mul_le_mul_of_nonneg_left hb (fac_pos (m*2+1)).le).trans h
  have hd : 0 < fac m*(fac 2)^m*e0^(m*2) := by positivity [fac_pos m,fac_pos 2,e0_pos]
  have ht : 0 < ((m:ℝ)+1)*fac 2*e0^2 := by positivity [fac_pos 2,e0_pos]
  unfold base
  rw [show (m+1)*2+1=(m*2+1)+2 by ring, show (m+1)*2=m*2+2 by ring,
      pow_add e0 (m*2) 2, fac_succ m, pow_succ (fac 2) m]
  have he : (((m:ℝ)+1)*fac m)*((fac 2)^m*fac 2)*(e0^(m*2)*e0^2) =
    (fac m*(fac 2)^m*e0^(m*2))*(((m:ℝ)+1)*fac 2*e0^2) := by ring
  rw [he, div_le_div_iff₀ hd (mul_pos hd ht)]
  nlinarith only [mul_le_mul_of_nonneg_right hN hd.le]

theorem base_all_two (m : ℕ) (hm : 7 ≤ m) : 1 ≤ base m 2 := by
  induction m, hm using Nat.le_induction with
  | base => exact base_seven_two
  | succ m hm ih => exact ih.trans (base_m_step_two (by omega))

theorem m_block_bound {m k : ℕ} (hm : 4 ≤ m) (hk : 3 ≤ k) :
    ((m:ℝ)+1)*fac k*e0^k ≤
      ∏ j ∈ Finset.range k, (↑(m*k+1 : ℕ)+(j:ℝ)+1) := by
  obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1, by omega⟩
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hlR : (3:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hk
  have h0 : ((m:ℝ)+1)*e0 ≤ (m:ℝ)*(l+1)+2 := by
    have H : e0 ≤ 14/5 := by norm_num [e0]
    have hp : (0:ℝ) ≤ (m:ℝ)+1 := by positivity
    have hw := mul_nonneg (by linarith : 0 ≤ (m:ℝ)) (by linarith : 0 ≤ (l:ℝ)+1-3)
    nlinarith only [hmR, hw, mul_le_mul_of_nonneg_left H hp]
  have hfac : fac (l+1) = ∏ j ∈ Finset.range l, ((j:ℝ)+2) := by
    have h := fac_block 1 l
    have h1 : fac 1 = 1 := by norm_num [fac]
    rw [h1, one_mul] at h
    convert h using 1
    · congr 1 <;> omega
    · apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
  have help : (∏ j ∈ Finset.range l, e0*((j:ℝ)+2)) ≤
      ∏ j ∈ Finset.range l, ((m:ℝ)*(l+1)+(j:ℝ)+3) := by
    apply Finset.prod_le_prod
    · intro j hj
      positivity [e0_pos]
    · intro j hj
      have hj' : j < l := Finset.mem_range.mp hj
      have hjR : (j:ℝ) < l := by exact_mod_cast hj'
      have hE : e0 ≤ 3 := by norm_num [e0]
      have hJ : (0:ℝ) ≤ (j:ℝ)+2 := by positivity
      have hM := mul_nonneg (by linarith : 0 ≤ (m:ℝ)-4) (by positivity : 0 ≤ (l:ℝ)+1)
      nlinarith only [hjR, hM, mul_le_mul_of_nonneg_right hE hJ]
  have hp0 : 0 ≤ ((m:ℝ)+1)*e0 := by positivity [e0_pos]
  have hp1 : 0 ≤ ∏ j ∈ Finset.range l, (e0*((j:ℝ)+2)) := by
    apply Finset.prod_nonneg
    intro j hj
    positivity [e0_pos]
  have hpos : 0 ≤ ∏ j ∈ Finset.range l, ((m:ℝ)*(l+1)+(j:ℝ)+3) := hp1.trans help
  have hP := mul_le_mul help h0 hp0 hpos
  rw [Finset.prod_mul_distrib] at hP
  simp only [Finset.prod_const, Finset.card_range, ← hfac] at hP
  rw [Finset.prod_range_succ']
  push_cast
  rw [pow_succ]
  convert hP using 1 <;> first | rfl | ring

theorem base_m_step {m k : ℕ} (hm : 4 ≤ m) (hk : 3 ≤ k) :
    base m k ≤ base (m+1) k := by
  have h := m_block_bound hm hk
  have hp := mul_le_mul_of_nonneg_left h (fac_pos (m*k+1)).le
  rw [← fac_block] at hp
  have hd : 0 < fac m*(fac k)^m*e0^(m*k) := by positivity [fac_pos m,fac_pos k,e0_pos]
  have ht : 0 < ((m:ℝ)+1)*fac k*e0^k := by positivity [fac_pos k,e0_pos]
  unfold base
  rw [show (m+1)*k+1=(m*k+1)+k by ring, show (m+1)*k=m*k+k by ring,
      pow_add e0 (m*k) k, fac_succ m, pow_succ (fac k) m]
  have he : (((m:ℝ)+1)*fac m)*((fac k)^m*fac k)*(e0^(m*k)*e0^k) =
    (fac m*(fac k)^m*e0^(m*k))*(((m:ℝ)+1)*fac k*e0^k) := by ring
  rw [he, div_le_div_iff₀ hd (mul_pos hd ht)]
  nlinarith only [mul_le_mul_of_nonneg_right hp hd.le]

theorem base_all_large (m k : ℕ) (hm : 4 ≤ m) (hk : 3 ≤ k) :
    1 ≤ base m k := by
  have first : 1 ≤ base m 3 := by
    induction m, hm using Nat.le_induction with
    | base => exact base_four_three
    | succ m hm ih => exact ih.trans (base_m_step hm le_rfl)
  induction k, hk using Nat.le_induction with
  | base => exact first
  | succ k hk ih => exact ih.trans (base_k_step hm (by omega))

theorem baseline_exp (m k : ℕ) :
    base m k ≤ fac (m*k+1)/(fac m*(fac k)^m*(Real.exp 1)^(m*k)) := by
  have he : Real.exp 1 ≤ e0 := Real.exp_one_lt_d9.le.trans (by norm_num [e0])
  have he' := pow_le_pow_left₀ (Real.exp_pos 1).le he (m*k)
  have ha : 0 < fac m*(fac k)^m := by positivity [fac_pos m,fac_pos k]
  unfold base
  apply div_le_div_of_nonneg_left (fac_pos _).le (by positivity [ha,Real.exp_pos]) 
  exact mul_le_mul_of_nonneg_left he' ha.le

#print axioms baseline_exp
#print axioms m_block_bound
#print axioms base_all_large
#print axioms base_all_two
#print axioms base_k_step
#print axioms base_four_three
#print axioms base_seven_two

end
end OSP.MarcusBaseline
