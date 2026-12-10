import MarcusCoefficients
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
open scoped BigOperators
open Complex

namespace OSP.MarcusPhase

theorem phase_orthogonal {L j k : ℕ} {w : ℂ} (h : IsPrimitiveRoot w L)
    (hL : L ≠ 0) (hj : j < L) (hk : k < L) :
    (∑ t ∈ Finset.range L, w ^ (t*j) * (starRingEnd ℂ) (w ^ (t*k))) =
      if j = k then (L : ℂ) else 0 := by
  have hw : w ≠ 0 := h.ne_zero hL
  have hn : ‖w‖ = 1 := by
    have H := congrArg norm h.pow_eq_one
    rw [norm_pow, norm_one] at H
    exact (pow_left_inj₀ (norm_nonneg w) (by norm_num : (0:ℝ) ≤ 1) hL).mp
      (by simpa using H)
  have hc : (starRingEnd ℂ) w = w⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  have H (t : ℕ) : w ^ (t*j) * (starRingEnd ℂ) (w ^ (t*k)) =
      (w ^ ((j : ℤ) - (k : ℤ))) ^ t := by
    rw [map_pow, hc, inv_pow, ← div_eq_mul_inv]
    rw [← zpow_natCast w (t*j), ← zpow_natCast w (t*k), ← zpow_sub₀ hw]
    rw [← zpow_natCast _ t, ← zpow_mul]
    push_cast
    ring_nf
  simp_rw [H]
  split_ifs with he
  · subst k
    simp
  · have hnot : w ^ ((j : ℤ)-(k : ℤ)) ≠ 1 := by
      intro hh
      have hd := (h.zpow_eq_one_iff_dvd _).mp hh
      have hj' : (j : ℤ) < L := by exact_mod_cast hj
      have hk' : (k : ℤ) < L := by exact_mod_cast hk
      have hab : |(j : ℤ)-(k : ℤ)| < L := by
        rw [abs_lt]
        constructor <;> omega
      have hz := Int.eq_zero_of_abs_lt_dvd hd hab
      apply he
      omega
    have hpow : (w ^ ((j:ℤ)-(k:ℤ))) ^ L = 1 := by
      rw [← zpow_natCast _ L, ← zpow_mul, mul_comm, zpow_mul, h.zpow_eq_one, one_zpow]
    have hm := geom_sum_mul (w ^ ((j : ℤ)-(k : ℤ))) L
    rw [hpow, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hnot)

theorem phase_parseval {L m : ℕ} {w : ℂ} (h : IsPrimitiveRoot w L) (hL : L ≠ 0)
    (hm : m ≤ L) (c : ℕ → ℂ) :
    (∑ t ∈ Finset.range L,
      (Complex.normSq (∑ j ∈ Finset.range m, c j * w ^ (t*j)) : ℂ)) =
    (L : ℂ) * ∑ j ∈ Finset.range m, (Complex.normSq (c j) : ℂ) := by
  classical
  simp only [← Complex.mul_conj, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k, 2, t]
    rw [show (c k * w^(t*k)) * ((starRingEnd ℂ) (c j) * (starRingEnd ℂ) (w^(t*j))) =
      (c k * (starRingEnd ℂ) (c j)) * (w^(t*k)*(starRingEnd ℂ) (w^(t*j))) by ring]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [phase_orthogonal h hL (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)
        (lt_of_lt_of_le (Finset.mem_range.mp hj) hm), if_pos rfl]
    ring
  · intro k hk hkj
    rw [phase_orthogonal h hL (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)
        (lt_of_lt_of_le (Finset.mem_range.mp hj) hm), if_neg hkj, mul_zero]
  · exact fun hn => False.elim (hn hj)

open OSP.MarcusMoments OSP.MarcusCoefficients in
theorem phase_product_coeffs {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α → ℂ) (z : ℂ) :
    (∏ i, (a i*z+b i)) = ∑ k ∈ Finset.range (Fintype.card α+1), coeff a b k * z^k := by
  classical
  rw [Fintype.prod_add]
  calc
    _ = ∑ s : Finset α, switchedProd a b s * z^s.card := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [switchedProd, Finset.prod_mul_distrib, Finset.prod_const]
      ring
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Finset α))) (t := Finset.range (Fintype.card α+1))
        (g := fun s : Finset α => s.card)
        (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [coeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]

open OSP.MarcusCoefficients in
theorem phase_product {α : Type*} [Fintype α] [DecidableEq α]
    {L : ℕ} {w : ℂ} (h : IsPrimitiveRoot w L) (hm : Fintype.card α < L) (a b : α → ℂ) :
    (∑ t ∈ Finset.range L, (Complex.normSq (∏ i, (a i*w^t+b i)) : ℂ)) =
    (L : ℂ) * ∑ k ∈ Finset.range (Fintype.card α+1), (Complex.normSq (coeff a b k) : ℂ) := by
  simp_rw [phase_product_coeffs, ← pow_mul]
  exact phase_parseval h (by omega) hm (coeff a b)

#print axioms phase_orthogonal
#print axioms phase_product
#print axioms phase_parseval
end OSP.MarcusPhase
