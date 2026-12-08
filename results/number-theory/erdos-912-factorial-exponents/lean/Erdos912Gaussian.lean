import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Filter Set MeasureTheory
open scoped Topology

namespace OSP.Erdos912
noncomputable section

def gaussian912 (s : ℝ) : ℝ := Real.exp (-2 * s^2)
def density912 (s : ℝ) : ℝ := (1-gaussian912 s)/s^2
def boundary912 (s : ℝ) : ℝ := (gaussian912 s-1)/s

theorem boundary912_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt boundary912 (density912 s - 4 * gaussian912 s) s := by
  have h1 : HasDerivAt (fun x : ℝ => -2*x^2) (-4*s) s := by
    have h := (hasDerivAt_pow 2 s).const_mul (-2)
    have he : (-2:ℝ) * ((↑(2:ℕ):ℝ) * s ^ (2-1:ℕ)) = -4*s := by norm_num; ring
    rwa [he] at h
  have hg : HasDerivAt gaussian912 (gaussian912 s*(-4*s)) s := h1.exp
  have hh := (hg.sub_const 1).div (hasDerivAt_id s) hs.ne'
  change HasDerivAt boundary912 ((gaussian912 s*(-4*s)*s-(gaussian912 s-1)*1)/s^2) s at hh
  rw [show (gaussian912 s*(-4*s)*s-(gaussian912 s-1)*1)/s^2 = density912 s - 4*gaussian912 s by unfold density912; field_simp [hs.ne']; ring] at hh
  exact hh

theorem truncatedGaussian912 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, density912 s) =
     boundary912 b - boundary912 a + 4 * (∫ s in a..b, gaussian912 s) := by
  have hdiff : ∀ s ∈ Icc a b, HasDerivAt boundary912 (density912 s - 4*gaussian912 s) s :=
    fun s hs => boundary912_deriv (ha.trans_le hs.1)
  have hdcont : ContinuousOn density912 (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply (continuousOn_const.sub (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).continuousOn).div
      (continuous_id.pow 2).continuousOn
    intro s hs
    exact pow_ne_zero 2 (ha.trans_le hs.1).ne'
  have hgcont : Continuous gaussian912 := Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hdi : IntervalIntegrable density912 volume a b := hdcont.intervalIntegrable
  have hgi : IntervalIntegrable gaussian912 volume a b := hgcont.intervalIntegrable a b
  have hfour : IntervalIntegrable (fun x => 4*gaussian912 x) volume a b := hgi.const_mul 4
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx => hdiff x ⟨hx.1.le,hx.2.le⟩) (hdi.sub hfour)
  rw [intervalIntegral.integral_sub hdi hfour, intervalIntegral.integral_const_mul] at he
  linarith

theorem boundary912_bounds {x : ℝ} (hx : 0 < x) :
    |boundary912 x| ≤ 2*x ∧ |boundary912 x| ≤ 1/x := by
  have hxp : 0 ≤ x^2 := sq_nonneg _
  have hu : gaussian912 x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hl : 1-2*x^2 ≤ gaussian912 x := by
    convert Real.add_one_le_exp (-2*x^2) using 1 <;> [ring; rfl]
  have hp : 0 < gaussian912 x := Real.exp_pos _
  rw [boundary912,abs_div,abs_of_pos hx,abs_of_nonpos (sub_nonpos.mpr hu)]
  constructor
  · rw [div_le_iff₀ hx]; linarith
  · apply div_le_div_of_nonneg_right _ hx.le; linarith

def gaussLo912 (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def gaussHi912 (n : ℕ) : ℝ := (n:ℝ)+1

theorem gaussian_half912 :
    4 * (∫ s in Ioi (0:ℝ), gaussian912 s) = Real.sqrt (2*Real.pi) := by
  change 4 * (∫ s in Ioi (0:ℝ), Real.exp (-2*s^2)) = _
  rw [integral_gaussian_Ioi]
  have h := Real.sq_sqrt (show 0 ≤ Real.pi/2 by positivity)
  have hh := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  nlinarith [Real.sqrt_nonneg (Real.pi/2), Real.sqrt_nonneg (2*Real.pi)]


theorem truncatedGaussian912_tendsto :
    Tendsto (fun n : ℕ => ∫ s in gaussLo912 n..gaussHi912 n, density912 s)
      atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
  have hLo : Tendsto gaussLo912 atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hHi : Tendsto gaussHi912 atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)) b] with n hn
    dsimp [gaussHi912]
    linarith
  have hl (n : ℕ) : 0 < gaussLo912 n := by dsimp [gaussLo912]; positivity
  have hh (n : ℕ) : 0 < gaussHi912 n := by dsimp [gaussHi912]; positivity
  have hlh (n : ℕ) : gaussLo912 n ≤ gaussHi912 n := by
    dsimp [gaussLo912,gaussHi912]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hbr : Tendsto (fun n => boundary912 (gaussHi912 n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ (Eventually.of_forall fun n => (abs_le.mp (boundary912_bounds (hh n)).2).1)
      (Eventually.of_forall fun n => (abs_le.mp (boundary912_bounds (hh n)).2).2)
    · simpa [gaussLo912,gaussHi912] using hLo.neg
    · exact hLo
  have hbl : Tendsto (fun n => boundary912 (gaussLo912 n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ (Eventually.of_forall fun n => (abs_le.mp (boundary912_bounds (hl n)).1).1)
      (Eventually.of_forall fun n => (abs_le.mp (boundary912_bounds (hl n)).1).2)
    · simpa using (hLo.const_mul 2).neg
    · simpa using hLo.const_mul 2
  have hgc : Continuous gaussian912 := Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hpr : Tendsto (fun n => ∫ s in (0:ℝ)..gaussHi912 n, gaussian912 s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), gaussian912 s)) :=
    intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).integrableOn hHi
  have hsm : Tendsto (fun n => ∫ s in (0:ℝ)..gaussLo912 n, gaussian912 s) atTop (𝓝 0) := by
    apply squeeze_zero _ _ hLo
    · intro n
      exact intervalIntegral.integral_nonneg_of_forall (hl n).le (fun s => (Real.exp_pos _).le)
    · intro n
      calc
        _ ≤ ∫ s in (0:ℝ)..gaussLo912 n, (1:ℝ) :=
          intervalIntegral.integral_mono_on (hl n).le
            (hgc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            (fun s _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))
        _ = _ := by simp
  have hg' : Tendsto (fun n => ∫ s in gaussLo912 n..gaussHi912 n, gaussian912 s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), gaussian912 s)) := by
    have ht := hpr.sub hsm
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards with n
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hgc.intervalIntegrable 0 (gaussLo912 n))
      (hgc.intervalIntegrable (gaussLo912 n) (gaussHi912 n))
    linarith
  have h := (hbr.sub hbl).add (hg'.const_mul 4)
  rw [sub_self, zero_add, gaussian_half912] at h
  exact h.congr' (Eventually.of_forall fun n => (truncatedGaussian912 _ _ (hl n) (hlh n)).symm)

#print axioms truncatedGaussian912_tendsto

#print axioms truncatedGaussian912
#print axioms gaussian_half912
end
end OSP.Erdos912
