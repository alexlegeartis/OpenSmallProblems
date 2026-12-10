import MarcusSpectral
open scoped BigOperators
namespace OSP.MarcusSpectralPoly
noncomputable section

def pair (n : ℕ) (a b : ℝ) : ℝ := ∑ i ∈ Finset.range (n+1), a^i*b^(n-i)

theorem pair_formula (n : ℕ) (hn : n≤6) (a b : ℝ) :
    pair n a b =
      let s := (a+b)/2
      let d := ((a-b)/2)^2
      match n with
      | 0 => 1
      | 1 => 2*s
      | 2 => 3*s^2+d
      | 3 => 4*s^3+4*s*d
      | 4 => 5*s^4+10*s^2*d+d^2
      | 5 => 6*s^5+20*s^3*d+6*s*d^2
      | 6 => 7*s^6+35*s^4*d+21*s^2*d^2+d^3
      | _ => 0 := by
  interval_cases n <;> norm_num [pair, Finset.sum_range_succ] <;> ring

theorem pair_mono (n : ℕ) (hn : n≤6) (a b c d : ℝ)
    (hs : a+b=c+d) (h0 : 0≤a+b) (hd : ((a-b)/2)^2 ≤ ((c-d)/2)^2) :
    pair n a b ≤ pair n c d := by
  rw [pair_formula n hn, pair_formula n hn,hs]
  set t := (c+d)/2
  set x := ((a-b)/2)^2
  set y := ((c-d)/2)^2
  have ht : 0≤t := by dsimp [t]; linarith
  have hx : 0≤x := sq_nonneg _
  have h2 := pow_le_pow_left₀ hx hd 2
  have h3 := pow_le_pow_left₀ hx hd 3
  have H (r : ℝ) (hr : 0≤r) : r*x≤r*y := mul_le_mul_of_nonneg_left hd hr
  have H2 (r : ℝ) (hr : 0≤r) : r*x^2≤r*y^2 := mul_le_mul_of_nonneg_left h2 hr
  interval_cases n
  · norm_num
  · norm_num
  · simpa only using (add_le_add_right hd (3*t^2))
  · simpa only [← mul_assoc] using (add_le_add_right (H (4*t) (by positivity)) (4*t^3))
  · simpa only [← mul_assoc] using (add_le_add (add_le_add_right (H (10*t^2) (by positivity)) (5*t^4)) h2)
  · simpa only [← mul_assoc] using (add_le_add (add_le_add_right (H (20*t^3) (by positivity)) (6*t^5)) (H2 (6*t) (by positivity)))
  · simpa only [← mul_assoc] using (add_le_add (add_le_add (add_le_add_right (H (35*t^4) (by positivity)) (7*t^6)) (H2 (21*t^2) (by positivity))) h3)

def triple (n : ℕ) (a b c : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), b^j*pair (n-j) a c

theorem pair_le_combined (n : ℕ) (hn : n≤6) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    pair n a b ≤ (a+b)^n := by
  interval_cases n <;> norm_num [pair, Finset.sum_range_succ]
  all_goals nlinarith [mul_nonneg ha hb,
    mul_nonneg (pow_nonneg ha 2) hb, mul_nonneg ha (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) hb, mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2),
    mul_nonneg ha (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 4) hb,mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3),mul_nonneg ha (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg ha 5) hb,mul_nonneg (pow_nonneg ha 4) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 4),mul_nonneg ha (pow_nonneg hb 5)]

theorem pair_symm (n : ℕ) (hn : n≤6) (a b : ℝ) : pair n a b=pair n b a := by
  interval_cases n <;> norm_num [pair, Finset.sum_range_succ] <;> ring

theorem triple_swap_ab (n : ℕ) (hn : n≤6) (a b c : ℝ) :
    triple n a b c=triple n b a c := by
  interval_cases n <;> norm_num [triple,pair, Finset.sum_range_succ] <;> ring

theorem triple_bound (n : ℕ) (hn : n≤6) (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : b≤a) (hac : c≤a) (ht : a+b+c=1) :
    triple n a b c ≤ pair n (max a (1/2)) (1-max a (1/2)) := by
  by_cases H : (1/2:ℝ)≤a
  · rw [max_eq_left H,triple_swap_ab n hn]
    unfold triple
    have K : 1-a=b+c := by linarith
    rw [K,pair]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (pair_le_combined (n-j) (by omega) b c hb hc) (pow_nonneg ha _))
  · rw [max_eq_right (le_of_not_ge H)]
    have Hc : 0≤c+a-1/2 := by linarith
    have Ht : (1/2:ℝ) + (c+a-1/2)=a+c := by ring
    have Hd : ((a-c)/2)^2≤((1/2-(c+a-1/2))/2)^2 := by
      apply (sq_le_sq₀ (by linarith) (by linarith)).2
      linarith
    calc
      _ ≤ triple n (1/2) b (c+a-1/2) := by
        unfold triple
        exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (pair_mono (n-j) (by omega) a c (1/2) (c+a-1/2) Ht.symm (by linarith) Hd) (pow_nonneg hb _))
      _ ≤ _ := by
        rw [triple_swap_ab n hn]
        unfold triple pair
        refine Finset.sum_le_sum (fun j _ => ?_)
        have K : b+(c+a-1/2)=1-1/2 := by linarith
        have P := pair_le_combined (n-j) (by omega) b (c+a-1/2) hb Hc
        rw [K] at P
        exact mul_le_mul_of_nonneg_left P (by positivity)

#print axioms triple_bound
end
end OSP.MarcusSpectralPoly
