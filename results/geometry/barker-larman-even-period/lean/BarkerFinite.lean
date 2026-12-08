import BarkerMass
import BarkerCoincidence

open Set Function MeasureTheory
namespace OSP.Barker
namespace LiftPair
variable (P : LiftPair)

theorem gapD_continuous {r : ℝ} (hT : P.T = 2*Real.pi) : Continuous (P.gapD r) := by
  have hf (x : ℝ) : (P.F x-x)/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [(P.F_disp x).1,Real.pi_pos],by linarith [(P.F_disp x).2]⟩
  have hg (x : ℝ) : (P.G x-x)/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [(P.G_disp x).1,Real.pi_pos],by linarith [(P.G_disp x).2]⟩
  have htan {f : ℝ → ℝ} (hc : Continuous f)
      (hp : ∀ x, f x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
      Continuous (fun x => arm r (2*f x)) := by
    have ht : Continuous (fun x => Real.tan (f x)) :=
      ((Real.continuous_sin.comp hc).div (Real.continuous_cos.comp hc)
        (fun x => (Real.cos_pos_of_mem_Ioo (hp x)).ne')) |>.congr (by
          intro x
          simp [Real.tan_eq_sin_div_cos])
    have hv : Continuous (fun x => r * Real.tan (f x)) := (continuous_const (y := r)).mul ht
    simpa [arm] using hv
  have hf' := htan ((P.continuous_F.sub continuous_id).div_const 2) hf
  have hg' := htan ((P.continuous_G.sub continuous_id).div_const 2) hg
  convert hf'.sub hg' using 1
  ext x
  simp [gapD] <;> ring_nf

theorem gap_mass_pos {r : ℝ} (hr : 0<r) (hT : P.T=2*Real.pi)
    {a b : ℝ} (h : P.IsGap a b) : 0 < P.gapMass r a b := by
  obtain ⟨B,hB,hBp,hbounds⟩ := P.disp_uniform hT
  rw [gapMass, setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le h.1.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((P.gapD_continuous hT).abs.intervalIntegrable a b) ?_ h.1
  intro x hx
  apply abs_pos.mpr
  rw [gapD,sub_ne_zero]
  exact fun he => h.2.2.2 x hx (sub_left_inj.mp ((tan_arm_monotone hr hBp).injOn
    ⟨by linarith [(P.F_disp x).1],(hbounds x).1⟩
    ⟨by linarith [(P.G_disp x).1],(hbounds x).2⟩ he))

theorem gapD_bounded {r : ℝ} (hT : P.T=2*Real.pi) :
    ∃ M : ℝ, 0<M ∧ ∀ x, |P.gapD r x| ≤ M := by
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 P.T).Nonempty from ⟨0,le_rfl,P.T_pos.le⟩)
    (P.gapD_continuous (r:=r) hT).abs.continuousOn
  refine ⟨|P.gapD r s|+1,by positivity,?_⟩
  intro x
  obtain ⟨k,hk⟩ := fundamental P.T P.T_pos x
  have hshift (z : ℝ) : P.gapD r (z+k*P.T) = P.gapD r z := by
    simp only [gapD,P.translate_F,P.translate_G,add_sub_add_right_eq_sub]
  have he : x = x-k*P.T+k*P.T := by ring
  have hsame := (congrArg (P.gapD r) he).trans (hshift (x-k*P.T))
  rw [hsame]
  have h' := hmax (show x-k*P.T ∈ Icc 0 P.T from ⟨hk.1,hk.2.le⟩)
  change |P.gapD r (x-k*P.T)| ≤ |P.gapD r s| at h'
  linarith

theorem gap_recurrence {r : ℝ} (hr : 0<r) (hT : P.T=2*Real.pi)
    (hEq : ∀ x, P.gapD r x = arm r (P.F.symm x-x)-arm r (P.G.symm x-x))
    {a b : ℝ} (h : P.IsGap a b) :
    ∃ n : ℕ, 0<n ∧ ∃ k : ℤ, (P.F^[n]) a = a+k*P.T := by
  obtain ⟨M,hM,hbound⟩ := P.gapD_bounded (r:=r) hT
  apply P.gap_recurrence_of_width h (div_pos (P.gap_mass_pos hr hT h) hM)
  intro n
  have hmass : P.gapMass r ((P.F^[n]) a) ((P.F^[n]) b) = P.gapMass r a b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [iterate_succ_apply', ih] using
        (P.gap_mass_invariant hr hT hEq (P.gap_iter h n)).symm
  have hu := (P.gap_iter h n).1.le
  have hupper (u v : ℝ) (huv : u ≤ v) : P.gapMass r u v ≤ (v-u)*M := by
    rw [gapMass,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le huv,
      ← show (∫ _ in u..v, M) = (v-u)*M by rw [intervalIntegral.integral_const,smul_eq_mul]]
    exact intervalIntegral.integral_mono_on huv
      ((P.gapD_continuous hT).abs.intervalIntegrable u v)
      (continuous_const.intervalIntegrable u v) (fun x _ => hbound x)
  apply (div_le_iff₀ hM).mpr
  rw [← hmass]
  exact hupper _ _ hu

#print axioms gap_recurrence
end LiftPair
end OSP.Barker
