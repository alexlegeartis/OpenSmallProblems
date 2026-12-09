import SmoothAsymptotic
open scoped BigOperators
namespace OSP.Erdos961
def blockProd (n d : ℕ) : ℕ := ∏ i ∈ Finset.range d, (n+i)

theorem prime_dvd_prod_some {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (h : p ∣ ∏ i ∈ S, f i) : ∃ i ∈ S, p ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, hp.dvd_mul] at h
    rcases h with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj,hj'⟩

theorem blockProd_ne {n d : ℕ} (hn : 0 < n) : blockProd n d ≠ 0 := by
  unfold blockProd
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)

theorem total_incidence_general {k n L : ℕ} (hn₀ : 0 < n) (h : ∀ i < L, smooth k (n+i)) :
    (∑ i ∈ Finset.range L, Real.log (radical (n+i) : ℝ)) =
    ∑ p ∈ cutoffPrimes k, ((hitIndices n L p).card : ℝ) * Real.log (p : ℝ) := by
  classical
  simp only [log_radical_eq]
  have parse (i : ℕ) (hi : i ∈ Finset.range L) :
      (n+i).primeFactors = (cutoffPrimes k).filter (fun p => p ∣ n+i) := by
    ext p
    have hn : n+i ≠ 0 := by omega
    simp only [Nat.mem_primeFactors_of_ne_zero hn, cutoffPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hp => ⟨⟨by have := h i (Finset.mem_range.mp hi) p hp.1 hp.2; omega,hp.1⟩,hp.2⟩,
      fun hp => ⟨hp.1.2,hp.2⟩⟩
  calc
    _ = ∑ i ∈ Finset.range L, ∑ p ∈ cutoffPrimes k,
        if p ∣ n+i then Real.log p else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [parse i hi, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl


theorem incidence_bound_general {k n L : ℕ} (hn₀ : 0 < n) (h : ∀ i < L, smooth k (n+i)) (hL : 0 < L) :
    (∑ i ∈ Finset.range L, Real.log (radical (n+i) : ℝ)) ≤
      theta k + (L : ℝ) * Real.log (L : ℝ) := by
  rw [total_incidence_general hn₀ h]
  calc
    _ ≤ ∑ p ∈ cutoffPrimes k, (((L/p : ℕ) : ℝ)+1) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hP : p.Prime := (Finset.mem_filter.mp hp).2
      apply mul_le_mul_of_nonneg_right _ (prime_log_nonneg hP)
      exact_mod_cast (hit_count (n:=n) (L:=L) (p:=p))
    _ = theta k + ∑ p ∈ cutoffPrimes k, ((L/p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib, one_mul, theta]
      ac_rfl
    _ ≤ _ := add_le_add_right ((weighted_floor_le k L).trans (log_factorial_le hL)) _

theorem primeFactors_block {k n L d r j : ℕ} (hn₀ : 0 < n) (H : ∀ i < L, smooth k (n+i)) (hr : r*d ≤ L)
    (hj : j < r) :
    (blockProd (n+j*d) d).primeFactors =
      (cutoffPrimes k).filter (fun p => p ∣ blockProd (n+j*d) d) := by
  have hn : 0 < n+j*d := by omega
  ext p
  simp only [Nat.mem_primeFactors_of_ne_zero (blockProd_ne hn), cutoffPrimes,
    Finset.mem_filter, Finset.mem_range]
  refine ⟨fun hp => ⟨⟨?_, hp.1⟩, hp.2⟩, fun hp => ⟨hp.1.2, hp.2⟩⟩
  obtain ⟨i,hi,hd⟩ := prime_dvd_prod_some hp.1 (Finset.range d) _ hp.2
  have hi' := Finset.mem_range.mp hi
  have hidx : j*d+i < L := by
    have hh := Nat.mul_le_mul_right d (show j+1 ≤ r by omega)
    rw [Nat.add_mul, one_mul] at hh
    omega
  have h := H (j*d+i) hidx p hp.1 (by simpa [Nat.add_assoc] using hd)
  omega

theorem block_hit_count {n L d r p : ℕ} (_hd : 0 < d) (hp : p.Prime) (hr : r*d ≤ L) :
    ((Finset.range r).filter (fun j => p ∣ blockProd (n+j*d) d)).card ≤
      (hitIndices n L p).card := by
  classical
  let B := (Finset.range r).filter (fun j => p ∣ blockProd (n+j*d) d)
  have ex (j : ℕ) (hj : j ∈ B) : ∃ i < d, p ∣ n+j*d+i := by
    obtain ⟨i,hi,hi'⟩ := prime_dvd_prod_some hp (Finset.range d) _ (Finset.mem_filter.mp hj).2
    exact ⟨i, Finset.mem_range.mp hi, hi'⟩
  let f (j : ℕ) := if hj : j ∈ B then j*d + (ex j hj).choose else 0
  have ff (j : ℕ) (hj : j ∈ B) : f j = j*d + (ex j hj).choose := dif_pos hj
  have fmap (j : ℕ) (hj : j ∈ B) : f j ∈ hitIndices n L p := by
    obtain ⟨hi,hp'⟩ := (ex j hj).choose_spec
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hh := Nat.mul_le_mul_right d (show j+1 ≤ r by omega)
    rw [Nat.add_mul, one_mul] at hh
    rw [ff j hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.add_assoc] using hp'⟩
  have fdiv (j : ℕ) (hj : j ∈ B) : f j/d = j := by
    rw [ff j hj]
    apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.add_mul, one_mul]
    have := (ex j hj).choose_spec.1
    omega
  exact Finset.card_le_card_of_injOn f fmap (fun j hj i hi he => by
    have := congrArg (· / d) he
    rwa [fdiv j hj, fdiv i hi] at this)

theorem block_incidence {k n L d r : ℕ} (hn₀ : 0 < n) (H : ∀ i < L, smooth k (n+i)) (hd : 0 < d)
    (hr : r*d ≤ L) (hL : 0 < L) :
    (∑ j ∈ Finset.range r, Real.log (radical (blockProd (n+j*d) d) : ℝ)) ≤
      theta k + (L : ℝ)*Real.log (L : ℝ) := by
  classical
  calc
    _ = ∑ j ∈ Finset.range r, ∑ p ∈ cutoffPrimes k,
        if p ∣ blockProd (n+j*d) d then Real.log p else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [log_radical_eq, primeFactors_block hn₀ H hr (Finset.mem_range.mp hj), Finset.sum_filter]
    _ ≤ ∑ p ∈ cutoffPrimes k, ((hitIndices n L p).card : ℝ) * Real.log p := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hp' := (Finset.mem_filter.mp hp).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast block_hit_count hd hp' hr)
        (prime_log_nonneg hp')
    _ ≤ _ := by rw [← total_incidence_general hn₀ H]; exact incidence_bound_general hn₀ H hL
#print axioms block_incidence
end OSP.Erdos961

namespace OSP.Erdos961

/-- Shorey–Tijdeman (2016, Theorem 8.1(b)), written in logarithmic form. -/
def FixedBlockRadical : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, d ≤ n →
      ((d : ℝ)-1-ε)*Real.log (n : ℝ) - K ≤ Real.log (radical (blockProd n d) : ℝ)

theorem block_average (st : FixedBlockRadical) (pnt : ThetaUpper)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ k₀ L₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ k ≥ k₀, ∀ n L, L₀ ≤ L → L₀ ≤ n → (∀ i < L, smooth k (n+i)) →
        (L : ℝ)*Real.log (n : ℝ) ≤
          (1+t)^2*(k : ℝ) + 6*(L : ℝ)*Real.log (L : ℝ) + 3*K*(L : ℝ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (3/t+2)
  have hd2 : 2 ≤ d := by
    have : (2:ℝ) ≤ d := by linarith [show 0 ≤ 3/t by positivity]
    exact_mod_cast this
  have hd0 : 0 < d := by omega
  have hd' : (d : ℝ)+1 ≤ (1+t)*((d : ℝ)-2) := by
    have h := (div_lt_iff₀ ht).mp (show 3/t < (d:ℝ)-2 by linarith)
    linarith
  obtain ⟨K,hK,hst⟩ := st d hd2 1 one_pos
  obtain ⟨k₀,hθ⟩ := pnt t ht
  refine ⟨k₀,d*d,K,hK,?_⟩
  intro k hk n L hL hn H
  let r := L/d
  have hrd : r*d ≤ L := Nat.div_mul_le_self L d
  have hdrl : d ≤ r := (Nat.le_div_iff_mul_le hd0).2 hL
  have hL0 : 0 < L := lt_of_lt_of_le (Nat.mul_pos hd0 hd0) hL
  have hnd : d ≤ n := (Nat.le_mul_of_pos_right d hd0).trans hn
  have hfit : (L : ℝ) ≤ (1+t)*((r:ℝ)*((d:ℝ)-2)) := by
    have hr' : L ≤ r*d+d := by
      have h := Nat.mod_add_div L d
      have hm := Nat.mod_lt L hd0
      dsimp only [r] at *
      rw [Nat.mul_comm] at h
      omega
    have hh : (L : ℝ) ≤ (r:ℝ)*d+d := by exact_mod_cast hr'
    have hh' : (d:ℝ) ≤ r := by exact_mod_cast hdrl
    have h₁ := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (r:ℝ) by positivity)
    nlinarith
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlbound : (r:ℝ)*(((d:ℝ)-2)*Real.log (n:ℝ)-K) ≤
      theta k + (L:ℝ)*Real.log (L:ℝ) := by
    calc
      _ = ∑ j ∈ Finset.range r, (((d:ℝ)-2)*Real.log (n:ℝ)-K) := by simp [nsmul_eq_mul, mul_sub]
      _ ≤ ∑ j ∈ Finset.range r, Real.log (radical (blockProd (n+j*d) d) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hi : n ≤ n+j*d := Nat.le_add_right _ _
        have hl : Real.log (n:ℝ) ≤ Real.log ((n+j*d:ℕ):ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hi)
        have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd2
        have h := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd')
        have hb := hst (n+j*d) (hnd.trans hi)
        linarith
      _ ≤ _ := block_incidence (by omega) H hd0 hrd hL0
  have hcoef : 0 ≤ 1+t := by positivity
  have hsum := mul_le_mul_of_nonneg_left hlbound hcoef
  have hT := mul_le_mul_of_nonneg_left (hθ k hk) hcoef
  have hrs : (r:ℝ) ≤ L := by exact_mod_cast Nat.div_le_self L d
  have hR : (1+t)*(r:ℝ) ≤ 3*(L:ℝ) := by
    exact (mul_le_mul_of_nonneg_left hrs hcoef).trans (by nlinarith)
  have hConst := mul_le_mul_of_nonneg_right hR hK
  have hLL : 0 ≤ (L:ℝ)*Real.log (L:ℝ) := mul_nonneg (show (0:ℝ) ≤ L by positivity)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega)))
  have hLog := mul_le_mul_of_nonneg_right (show 1+t ≤ 6 by linarith) hLL
  have hf := mul_le_mul_of_nonneg_right hfit hlog
  nlinarith

#print axioms block_average
end OSP.Erdos961
