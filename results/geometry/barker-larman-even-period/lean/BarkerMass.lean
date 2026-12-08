import BarkerFubini
import BarkerOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Function MeasureTheory
open scoped MeasureTheory
namespace OSP.Barker
noncomputable section
namespace LiftPair
variable (P : LiftPair)

theorem inv_disp_F (x : ℝ) : x - P.T/2 < P.F.symm x ∧ P.F.symm x < x := by
  have h := P.F_disp (P.F.symm x)
  rw [P.F.apply_symm_apply] at h
  exact ⟨by linarith [h.2],h.1⟩

theorem inv_disp_G (x : ℝ) : x - P.T/2 < P.G.symm x ∧ P.G.symm x < x := by
  have h := P.G_disp (P.G.symm x)
  rw [P.G.apply_symm_apply] at h
  exact ⟨by linarith [h.2],h.1⟩

theorem disp_uniform (hT : P.T=2*Real.pi) :
    ∃ B : ℝ, 0 < B ∧ B < Real.pi ∧
      (∀ x, P.F x-x ≤ B ∧ P.G x-x ≤ B) := by
  have hc : Continuous (fun x => max (P.F x-x) (P.G x-x)) :=
    (P.continuous_F.sub continuous_id).max (P.continuous_G.sub continuous_id)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 P.T).Nonempty from ⟨0,le_rfl,P.T_pos.le⟩) hc.continuousOn
  refine ⟨max (P.F s-s) (P.G s-s), (sub_pos.mpr (P.F_disp s).1).trans_le (le_max_left ..),
    max_lt (by linarith [(P.F_disp s).2]) (by linarith [(P.G_disp s).2]),?_⟩
  intro x
  obtain ⟨k,hk⟩ := fundamental P.T P.T_pos x
  have he : x = x-k*P.T+k*P.T := by ring
  have hf : P.F x-x=P.F (x-k*P.T)-(x-k*P.T) := by
    calc
      _ = P.F (x-k*P.T+k*P.T) - (x-k*P.T+k*P.T) := congrArg (fun z => P.F z-z) he
      _ = _ := by rw [P.translate_F]; ring
  have hg : P.G x-x=P.G (x-k*P.T)-(x-k*P.T) := by
    calc
      _ = P.G (x-k*P.T+k*P.T) - (x-k*P.T+k*P.T) := congrArg (fun z => P.G z-z) he
      _ = _ := by rw [P.translate_G]; ring
  have h' := hmax (show x-k*P.T ∈ Icc 0 P.T from ⟨hk.1,hk.2.le⟩)
  exact ⟨hf.le.trans ((le_max_left ..).trans h'),hg.le.trans ((le_max_right ..).trans h')⟩

def arm (r s : ℝ) : ℝ := r * Real.tan (s/2)

def gapD (r x : ℝ) : ℝ := arm r (P.F x-x) - arm r (P.G x-x)

def gapMass (r a b : ℝ) : ℝ := ∫ x in Ioo a b, |P.gapD r x|

theorem tan_arm_monotone {r B : ℝ} (hr : 0<r) (hBp : B<Real.pi) :
    StrictMonoOn (arm r) (Icc (-B) B) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_tan
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)) hr

def clippedWeight (r B s : ℝ) : ℝ := (r/2) * (1 / Real.cos ((max (-B) (min B s))/2)^2)

theorem weight_continuous {r B : ℝ} (hB : 0≤B) (hBp : B<Real.pi) :
    Continuous (clippedWeight r B) := by
  have hh : Continuous (fun x => (max (-B) (min B x))/2) := by fun_prop
  have hn (x : ℝ) : Real.cos ((max (-B) (min B x))/2) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    refine ⟨?_,?_⟩
    · linarith [le_max_left (-B) (min B x)]
    · have hh' : max (-B) (min B x) ≤ B := max_le (by linarith) (min_le_left ..)
      linarith
  exact continuous_const.mul (continuous_const.div ((Real.continuous_cos.comp hh).pow 2)
    (fun x => pow_ne_zero _ (hn x)))

theorem weight_is_deriv {r B s : ℝ} (hBp : B<Real.pi) (hs : s ∈ Icc (-B) B) :
    HasDerivAt (arm r) (clippedWeight r B s) s := by
  have htan := Real.hasDerivAt_tan_of_mem_Ioo
    (show s/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have hhalf : HasDerivAt (fun x : ℝ => x/2) (1/2) s :=
    (hasDerivAt_id s).div_const 2
  have hh := (htan.comp s hhalf).const_mul r
  have hW : clippedWeight r B s = r*((1 / Real.cos (s/2)^2)*(1/2)) := by
    simp only [clippedWeight, min_eq_right hs.2,max_eq_right hs.1]
    ring
  rw [hW]
  exact hh

theorem integrate_arm {r B u v c : ℝ} (hB : 0≤B) (hBp : B<Real.pi)
    (huv : u≤v) (hu : -B≤u-c) (hv : v-c≤B) :
    (∫ y in Ioo u v, clippedWeight r B (y-c)) = arm r (v-c) - arm r (u-c) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le huv]
  have hc : Continuous (fun y => clippedWeight r B (y-c)) :=
    (weight_continuous hB hBp).comp (continuous_id.sub continuous_const)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => arm r (y-c)) ?_
    (hc.intervalIntegrable u v)
  intro y hy
  rw [uIcc_of_le huv] at hy
  have hd := weight_is_deriv (r:=r) hBp (show y-c ∈ Icc (-B) B from
    ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  simpa only [Function.comp_def,id_eq,mul_one] using hd.comp y ((hasDerivAt_id y).sub_const c)

theorem integrate_inv_arm {r B u v c : ℝ} (hB : 0≤B) (hBp : B<Real.pi)
    (huv : u≤v) (hu : -B≤c-v) (hv : c-u≤B) :
    (∫ y in Ioo u v, clippedWeight r B (c-y)) = arm r (c-u) - arm r (c-v) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le huv,← neg_sub_neg]
  have hc : Continuous (fun y => clippedWeight r B (c-y)) :=
    (weight_continuous hB hBp).comp (continuous_const.sub continuous_id)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => - arm r (c-y)) ?_
    (hc.intervalIntegrable u v)
  intro y hy
  rw [uIcc_of_le huv] at hy
  have hd := weight_is_deriv (r:=r) hBp (show c-y ∈ Icc (-B) B from
    ⟨by linarith [hy.2],by linarith [hy.1]⟩)
  change HasDerivAt (-(fun y => arm r (c-y))) _ _
  simpa only [Function.comp_def,id_eq,zero_sub,mul_neg, mul_one, neg_neg] using
    (hd.comp y ((hasDerivAt_const y c).sub (hasDerivAt_id y))).neg

theorem gap_mass_invariant {r : ℝ} (hr : 0<r) (hT : P.T=2*Real.pi)
    (hEq : ∀ x, P.gapD r x = arm r (P.F.symm x-x)-arm r (P.G.symm x-x))
    {a b : ℝ} (h : P.IsGap a b) :
    P.gapMass r a b = P.gapMass r (P.F a) (P.F b) := by
  obtain ⟨B,hB,hBp,hbounds⟩ := P.disp_uniform hT
  let w := clippedWeight r B
  have hMono := tan_arm_monotone hr hBp
  have fw (x : ℝ) :
      (∫ y in Ioo (min (P.F x) (P.G x)) (max (P.F x) (P.G x)), w (y-x))
        = |P.gapD r x| := by
    have hf : P.F x-x ∈ Icc (-B) B :=
      ⟨by linarith [(P.F_disp x).1],(hbounds x).1⟩
    have hg : P.G x-x ∈ Icc (-B) B :=
      ⟨by linarith [(P.G_disp x).1],(hbounds x).2⟩
    rcases le_total (P.F x) (P.G x) with hle|hle
    · rw [min_eq_left hle,max_eq_right hle,integrate_arm hB.le hBp hle hf.1 hg.2,
        gapD,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn hf hg (by linarith)))]
    · rw [min_eq_right hle,max_eq_left hle,integrate_arm hB.le hBp hle hg.1 hf.2,
        gapD,abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn hg hf (by linarith)))]
  have armNeg (s : ℝ) : arm r (-s) = -arm r s := by
    simp [arm,neg_div,Real.tan_neg]
  have rv (x : ℝ) :
      (∫ y in Ioo (min (P.F.symm x) (P.G.symm x)) (max (P.F.symm x) (P.G.symm x)), w (x-y))
        = |P.gapD r x| := by
    rw [hEq]
    have hff : x - P.F.symm x ≤ B := by
      have h' := (hbounds (P.F.symm x)).1
      simpa using h'
    have hgg : x - P.G.symm x ≤ B := by
      have h' := (hbounds (P.G.symm x)).2
      simpa using h'
    have hf : P.F.symm x-x ∈ Icc (-B) B :=
      ⟨by linarith,by linarith [(P.inv_disp_F x).2]⟩
    have hg : P.G.symm x-x ∈ Icc (-B) B :=
      ⟨by linarith,by linarith [(P.inv_disp_G x).2]⟩
    rcases le_total (P.F.symm x) (P.G.symm x) with hle|hle
    · rw [min_eq_left hle,max_eq_right hle,
        integrate_inv_arm hB.le hBp hle (by linarith [(P.inv_disp_G x).2]) hff,
        show x-P.F.symm x=-(P.F.symm x-x) by ring,show x-P.G.symm x=-(P.G.symm x-x) by ring,
        armNeg,armNeg,abs_of_nonpos (sub_nonpos.mpr (hMono.monotoneOn hf hg (by linarith)))]
      ring
    · rw [min_eq_right hle,max_eq_left hle,
        integrate_inv_arm hB.le hBp hle (by linarith [(P.inv_disp_F x).2]) hgg,
        show x-P.F.symm x=-(P.F.symm x-x) by ring,show x-P.G.symm x=-(P.G.symm x-x) by ring,
        armNeg,armNeg,abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn hg hf (by linarith)))]
      ring
  have hv := weighted_strip_swap P.F P.G w (weight_continuous hB.le hBp) a b h.2.1 h.2.2.1
  simpa only [gapMass,fw,rv] using hv

#print axioms gap_mass_invariant

end LiftPair
end
end OSP.Barker
