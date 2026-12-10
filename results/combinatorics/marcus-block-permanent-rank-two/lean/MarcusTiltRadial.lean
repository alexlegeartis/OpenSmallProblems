import MarcusJensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
open scoped Interval
open Real MeasureTheory
open OSP.MarcusJensen

namespace OSP.MarcusTiltRadial
noncomputable section

def prim (x : ℝ) : ℝ := x^2 * Real.log x - x^2/2

theorem xlog_integral (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    (∫ x in a..b, 2*x*Real.log x) = prim b-prim a := by
  have hc : Continuous prim := by
    unfold prim
    have H := continuous_id.mul continuous_mul_log
    convert H.sub (((continuous_id.pow 2).div_const 2)) using 1
    funext x
    dsimp
    ring
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn ?_ ?_
  · intro x hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have A := ((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_log hx0.ne')
    have B := ((hasDerivAt_id x).pow 2).div_const 2
    have H := A.sub B
    convert H using 1
    · funext y
      rfl
    · norm_num [Pi.pow_apply]
      field_simp [hx0.ne']
      ring
  · exact ((continuous_mul_log.const_mul 2).intervalIntegrable a b).congr (by
      intro x hx
      ring)

theorem weighted_log_integrable (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => 2*x*Real.log x) volume a b := by
  apply ((continuous_mul_log.const_mul 2).intervalIntegrable a b).congr
  intro x hx
  ring

theorem one_sub_log_integral (a b : ℝ) (hab : a≤b) (hb : b≤1) :
    (∫ x in a..b, 2*x*Real.log (1-x)) =
      (2*(1-a)*Real.log (1-a)-2*(1-a)-prim (1-a)) -
      (2*(1-b)*Real.log (1-b)-2*(1-b)-prim (1-b)) := by
  let f : ℝ → ℝ := fun x => 2*Real.log x-2*x*Real.log x
  have H : (∫ x in a..b, 2*x*Real.log (1-x)) = ∫ y in (1-b)..(1-a), f y := by
    rw [← intervalIntegral.integral_comp_sub_left f 1]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [f]
    ring
  rw [H]
  unfold f
  rw [intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_log'.const_mul _) (weighted_log_integrable _ _),
    intervalIntegral.integral_const_mul,
    xlog_integral _ _ (by linarith) (by linarith), integral_log]
  ring

set_option maxHeartbeats 1500000 in
theorem weighted_radial (s : ℝ) (hs : 0≤s) (ht : s≤1) :
    (∫ x in (0:ℝ)..1, 2*x*rad s x) = -s-1/2 := by
  rcases hs.eq_or_lt with h0 | h0
  · subst s
    rw [intervalIntegral.integral_congr (g:=fun x => 2*x*Real.log x)]
    · rw [xlog_integral _ _ (by norm_num) (by norm_num)]
      norm_num [prim]
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      simp [rad,max_eq_left hx.1]
  rcases ht.eq_or_lt with h1 | h1
  · subst s
    rw [intervalIntegral.integral_congr (g:=fun x => 2*x*Real.log (1-x))]
    · rw [one_sub_log_integral _ _ (by norm_num) (by norm_num)]
      norm_num [prim]
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      simp [rad,max_eq_right (sub_nonneg.mpr hx.2)]
  have HF : IntervalIntegrable (fun x => 2*x*rad s x) volume 0 1 :=
    (rad_integrable s hs ht).continuousOn_mul (by fun_prop)
  have Il : IntervalIntegrable (fun x => 2*x*rad s x) volume 0 s :=
    HF.mono_set (by
      rw [Set.uIcc_of_le hs, Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
      exact Set.Icc_subset_Icc le_rfl ht)
  have Ir : IntervalIntegrable (fun x => 2*x*rad s x) volume s 1 :=
    HF.mono_set (by
      rw [Set.uIcc_of_le ht, Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
      exact Set.Icc_subset_Icc hs le_rfl)
  have el : Set.EqOn (fun x => 2*x*rad s x)
      (fun x => Real.log s*(2*x)+2*x*Real.log (1-x)) [[(0:ℝ),s]] := by
    intro x hx
    rw [Set.uIcc_of_le hs] at hx
    dsimp only
    rw [rad,max_eq_right (by nlinarith [hx.2]), Real.log_mul h0.ne' (by linarith [hx.2])]
    ring
  have er : Set.EqOn (fun x => 2*x*rad s x)
      (fun x => Real.log (1-s)*(2*x)+2*x*Real.log x) [[s,(1:ℝ)]] := by
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    dsimp only
    rw [rad,max_eq_left (by nlinarith [hx.1]), Real.log_mul (by linarith) (by linarith [hx.1])]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals Il Ir,
    intervalIntegral.integral_congr el,intervalIntegral.integral_congr er]
  have L0 : IntervalIntegrable (fun x : ℝ => Real.log (1-x)) volume 0 s := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a:=1-0) (b:=1-s)).comp_sub_left 1
  have L : IntervalIntegrable (fun x : ℝ => 2*x*Real.log (1-x)) volume 0 s :=
    L0.continuousOn_mul (by fun_prop : ContinuousOn (fun x : ℝ => 2*x) [[(0:ℝ),s]])
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop : Continuous (fun x : ℝ => Real.log s*(2*x))) 0 s) L,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop : Continuous (fun x : ℝ => Real.log (1-s)*(2*x))) s 1)
      (weighted_log_integrable _ _), one_sub_log_integral _ _ hs ht,
    xlog_integral _ _ hs ht]
  have It (a b : ℝ) : (∫ x in a..b, 2*x) = b^2-a^2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have E (a b c : ℝ) : (∫ x in a..b, c*(2*x)) = c*(b^2-a^2) := by
    rw [intervalIntegral.integral_const_mul,It]
  rw [E,E]
  simp [prim]
  ring

theorem weighted_jensen (f g : ℝ → ℝ)
    (hf : IntervalIntegrable (fun x => 2*x*f x) volume 0 1)
    (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ x ∈ Set.Ioo (0:ℝ) 1, (2*x)*Real.exp (f x) ≤ g x) :
    Real.exp (∫ x in (0:ℝ)..1, 2*x*f x) ≤ ∫ x in (0:ℝ)..1, g x := by
  let m := ∫ x in (0:ℝ)..1, 2*x*f x
  let l := fun x => Real.exp m * (2*x*f x+(1-m)*(2*x))
  have C : IntervalIntegrable (fun x : ℝ => (1-m)*(2*x)) volume 0 1 :=
    (show Continuous (fun x : ℝ => (1-m)*(2*x)) by fun_prop).intervalIntegrable _ _
  have E : (∫ x in (0:ℝ)..1, l x) = Real.exp m := by
    unfold l
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hf C,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id]
    change Real.exp m * (m + (1-m)*(2*(((1:ℝ)^2-0^2)/2))) = _
    ring
  have HL : IntervalIntegrable l volume 0 1 := (hf.add C).const_mul (Real.exp m)
  have K := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1)
    HL hg (fun x hx => by
      have W := mul_le_mul_of_nonneg_left (exp_tangent m (f x)) (by linarith [hx.1] : 0≤2*x)
      have V : l x = 2*x*(Real.exp m*(f x+(1-m))) := by simp [l]; ring
      rw [V]
      exact W.trans (h x hx))
  simpa only [E] using K

#print axioms weighted_jensen
#print axioms weighted_radial
end
end OSP.MarcusTiltRadial
