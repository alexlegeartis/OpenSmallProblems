import MarcusCircleMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Tactic
open scoped BigOperators Interval
open Filter MeasureTheory Metric Real

namespace OSP.MarcusLogMean
noncomputable section

theorem log_linear_circleAverage (a b : ℂ) :
    circleAverage (fun z => Real.log ‖a*z+b‖) 0 1 = Real.log (max ‖a‖ ‖b‖) := by
  by_cases ha : a = 0
  · simp [ha, circleAverage_const]
  let c : ℂ := -(b/a)
  have hc : ‖c‖ = ‖b‖ / ‖a‖ := by simp [c]
  have haz : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have E : circleAverage (fun z => Real.log ‖a*z+b‖) 0 1 =
      circleAverage (fun z => Real.log ‖a‖ + Real.log ‖z-c‖) 0 1 := by
    apply circleAverage_congr_codiscreteWithin _ (by norm_num)
    have H : {z | z ≠ c} ∈ codiscreteWithin (sphere (0 : ℂ) |(1:ℝ)|) := by
      apply codiscreteWithin_iff_locallyFiniteComplementWithin.2
      intro z hz
      use Set.univ
      simp only [univ_mem, Set.univ_inter, true_and]
      apply Set.Subsingleton.finite
      intro x hx y hy
      have hx' : x = c := by simpa using hx.2
      have hy' : y = c := by simpa using hy.2
      exact hx'.trans hy'.symm
    filter_upwards [H] with z hz
    have hz' : z ≠ c := hz
    rw [show a*z+b = a*(z-c) by dsimp [c]; field_simp; ring,
      norm_mul, Real.log_mul haz (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz'))]
  rw [E, circleAverage_fun_add (circleIntegrable_const (Real.log ‖a‖) 0 1)
    (circleIntegrable_log_norm_sub_const 1), circleAverage_const,
    circleAverage_log_norm_sub_const_eq_posLog, hc]
  by_cases h : ‖b‖ ≤ ‖a‖
  · rw [max_eq_left h, (posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr h), add_zero]
  · have hh : ‖a‖ ≤ ‖b‖ := le_of_lt (lt_of_not_ge h)
    have bn : ‖b‖ ≠ 0 := ne_of_gt ((norm_pos_iff.mpr ha).trans_le hh)
    rw [max_eq_right hh, posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact (one_le_div (norm_pos_iff.mpr ha)).mpr hh),
      Real.log_div bn haz]
    ring

theorem radial_log_unit (s : ℝ) (hs : 0 < s) (h1 : s < 1) :
    (∫ x : ℝ in 0..1, Real.log (max ((1-s)*x) (s*(1-x)))) = -1 := by
  let f : ℝ → ℝ := fun x => Real.log (max ((1-s)*x) (s*(1-x)))
  have il : IntervalIntegrable (fun x : ℝ => Real.log (1-x)) volume 0 s := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a:=1-0) (b:=1-s)).comp_sub_left 1
  have ir : IntervalIntegrable Real.log volume s 1 := intervalIntegral.intervalIntegrable_log'
  have el : Set.EqOn f (fun x => Real.log s + Real.log (1-x)) [[(0:ℝ),s]] := by
    intro x hx
    rw [Set.uIcc_of_le hs.le] at hx
    dsimp [f]
    rw [max_eq_right (by nlinarith [hx.2]), Real.log_mul hs.ne' (by linarith [hx.2])]
  have er : Set.EqOn f (fun x => Real.log (1-s) + Real.log x) [[s,(1:ℝ)]] := by
    intro x hx
    rw [Set.uIcc_of_le h1.le] at hx
    dsimp [f]
    rw [max_eq_left (by nlinarith [hx.1]), Real.log_mul (by linarith) (by linarith [hx.1])]
  have Il : IntervalIntegrable f volume 0 s :=
    ((intervalIntegrable_const (c:=Real.log s)).add il).congr (el.symm.mono Set.uIoc_subset_uIcc)
  have Ir : IntervalIntegrable f volume s 1 :=
    ((intervalIntegrable_const (c:=Real.log (1-s))).add ir).congr (er.symm.mono Set.uIoc_subset_uIcc)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals Il Ir,
    intervalIntegral.integral_congr el, intervalIntegral.integral_congr er,
    intervalIntegral.integral_add intervalIntegrable_const il,
    intervalIntegral.integral_add intervalIntegrable_const ir,
    intervalIntegral.integral_comp_sub_left Real.log 1]
  simp [integral_log]
  ring

theorem radial_log_unit_closed (s : ℝ) (hs : 0 ≤ s) (h1 : s ≤ 1) :
    (∫ x : ℝ in 0..1, Real.log (max ((1-s)*x) (s*(1-x)))) = -1 := by
  rcases hs.eq_or_lt with h0 | h0
  · subst s
    rw [intervalIntegral.integral_congr (g:=Real.log)]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      simp [max_eq_left hx.1]
  rcases h1.eq_or_lt with h1 | h1
  · subst s
    rw [intervalIntegral.integral_congr (g:= fun x => Real.log (1-x))]
    · rw [intervalIntegral.integral_comp_sub_left Real.log 1]
      simp
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      simp [max_eq_right (sub_nonneg.mpr hx.2)]
  exact radial_log_unit s h0 h1

theorem log_normSq_circleAverage (a b : ℂ) :
    circleAverage (fun z => Real.log (Complex.normSq (a*z+b))) 0 1 =
      Real.log (max (Complex.normSq a) (Complex.normSq b)) := by
  simp only [Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
  rw [show (fun z : ℂ => (2 : ℝ) * Real.log ‖a*z+b‖) =
    (fun z => (2 : ℝ) • Real.log ‖a*z+b‖) by rfl,
    circleAverage_fun_smul, log_linear_circleAverage]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h, max_eq_right (by gcongr)]
    simp [Real.log_pow, smul_eq_mul]
  · rw [max_eq_left h, max_eq_left (by gcongr)]
    simp [Real.log_pow, smul_eq_mul]

theorem single_unit_log_mean (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    (∫ x : ℝ in 0..1, circleAverage (fun z =>
      Real.log (Complex.normSq (a*(Real.sqrt x : ℂ)*z + b*(Real.sqrt (1-x) : ℂ)))) 0 1) = -1 := by
  rw [intervalIntegral.integral_congr (g:= fun x => Real.log
    (max ((1-Complex.normSq b)*x) (Complex.normSq b*(1-x))))]
  · exact radial_log_unit_closed _ (Complex.normSq_nonneg _)
      (by linarith [Complex.normSq_nonneg a])
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    dsimp only
    rw [log_normSq_circleAverage, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, ← pow_two, ← pow_two,
      Real.sq_sqrt hx.1, Real.sq_sqrt (sub_nonneg.mpr hx.2)]
    rw [show Complex.normSq a = 1-Complex.normSq b by linarith]

#print axioms log_linear_circleAverage
#print axioms single_unit_log_mean
#print axioms radial_log_unit
end
end OSP.MarcusLogMean
