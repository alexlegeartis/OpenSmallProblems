import LeeNoelMinimum
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

theorem uniform_descent_tube :
    ∃ C > 0, ∃ e > 0, ∃ b > 0, ∀ z ∈ stateBox, residual z < e → ∀ v ∈ Icc 0 b,
      (z,v) ∈ goodTube C ∧ |stateTilt z| < C ∧
      redLog (scale (stateZ z) v) (stateRate z+stateTilt z*v) ≤ redLog (stateZ z) (stateRate z)-v/50 ∧
      blueLog (scale (stateZ z) v) (stateRate z+stateTilt z*v) ≤ blueLog (stateZ z) (stateRate z)-v/50 := by
  obtain ⟨C,hC,e,he,b,hb,h⟩ := uniform_tube
  refine ⟨C,hC,e,he,b,hb, ?_⟩
  intro z hz hzr v hv
  have H (w : ℝ) (hw : w ∈ Icc 0 b) := h z hz hzr w hw
  have hv0 := H v hv
  refine ⟨hv0,hv0.2.1, ?_, ?_⟩
  · refine compareFromZero (f := fun w => redLog (scale (stateZ z) w) (stateRate z+stateTilt z*w))
      (g := fun w => redLog (stateZ z) (stateRate z)-w/50)
      (f' := dRed (stateZ z) (stateRate z) (stateTilt z)) (g' := fun _ => -(1:ℝ)/50)
      hv (by simp [scale_zero]) ?_ ?_ ?_
    · intro w hw
      have hh := H w hw
      refine derivative_red_path _ _ _ _ hh.2.2.1 hh.1.2.2.1 ?_
      unfold P
      linarith [hh.2.2.2.1]
    · intro w _
      convert! (((hasDerivAt_id w).div_const 50).const_sub (redLog (stateZ z) (stateRate z))) using 1 <;> ring
    · exact fun w hw => (H w hw).2.2.2.2.2.2.1.le
  · refine compareFromZero (f := fun w => blueLog (scale (stateZ z) w) (stateRate z+stateTilt z*w))
      (g := fun w => blueLog (stateZ z) (stateRate z)-w/50)
      (f' := dBlue (stateZ z) (stateRate z) (stateTilt z)) (g' := fun _ => -(1:ℝ)/50)
      hv (by simp [scale_zero]) ?_ ?_ ?_
    · intro w hw
      have hh := H w hw
      refine derivative_blue_path _ _ _ _ hh.2.2.2.2.2.1 ?_
      unfold Q
      linarith [hh.2.2.2.2.1]
    · intro w _
      convert! (((hasDerivAt_id w).div_const 50).const_sub (blueLog (stateZ z) (stateRate z))) using 1 <;> ring
    · exact fun w hw => (H w hw).2.2.2.2.2.2.2.le


def mkState (W : Graphon) (r : ℝ) : State :=
  ((profile W).x,r,(profile W).a,(profile W).b)

theorem mkState_mem (W : Graphon) {r : ℝ} (hr : r ∈ Icc 0 R)
    (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3)) : mkState W r ∈ stateBox :=
  ⟨hx,hr,triangle_bounds W,triangle_bounds (complement W)⟩

theorem red_exp_log {z : Profile} {r : ℝ} (hx : z.x ∈ Ioo (-1:ℝ) 1) (ha : 0 < z.a) :
    red z.x (A z) r = Real.exp (redLog z r) := by
  unfold red redLog S
  rw [Real.exp_add,Real.exp_log (show 0 < A z from mul_pos (by norm_num) ha),Real.rpow_def_of_pos (P_pos hx),mul_comm (Real.log (P z.x)) r]

theorem blue_exp_log {z : Profile} {r : ℝ} (hx : z.x ∈ Ioo (-1:ℝ) 1) (hb : 0 < z.b) :
    blue z.x (B z) r = Real.exp (blueLog z r) := by
  unfold blue blueLog U
  rw [sub_eq_add_neg, mul_neg, neg_neg, Real.exp_add,Real.exp_log (show 0 < B z from mul_pos (by norm_num) hb),
    Real.rpow_def_of_pos (Q_pos hx),mul_comm (Real.log (Q z.x)) r]

theorem positive_small_residual (e0 : ℝ) (he : 0 < e0) :
    ∃ δ0 > 0, ∀ δ ∈ Icc 0 δ0, ∀ Rf Bf : ℝ,
      Real.exp (-21*δ) ≤ Rf → Rf ≤ Real.exp δ →
      Real.exp (-21*δ) ≤ Bf → Bf ≤ Real.exp δ →
      (Rf-1)^2+(Bf-1)^2 < e0 := by
  let R (δ : ℝ) := (Real.exp δ-1)^2+(Real.exp (-21*δ)-1)^2
  have hR : Continuous R := by unfold R; fun_prop
  have hR0 : R 0 = 0 := by simp [R]
  have htarget : ∀ᶠ δ in 𝓝 (0:ℝ), R δ < e0/2 :=
    hR.continuousAt.eventually_lt continuousAt_const (by rw [hR0]; positivity)
  obtain ⟨b,hb,hh⟩ := Metric.mem_nhds_iff.mp htarget
  refine ⟨b/2,by positivity,fun δ hδ Rf Bf hrl hru hbl hbu => ?_⟩
  have hball : δ ∈ Metric.ball (0:ℝ) b := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,abs_of_nonneg hδ.1]
    linarith [hδ.2]
  have h : R δ < e0/2 := hh hball
  have hR' : (Rf-1)^2 ≤ R δ := by
    by_cases hr : 1 ≤ Rf
    · have h1 : (Rf-1)^2 ≤ (Real.exp δ-1)^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hr) (sub_le_sub_right hru _) _
      unfold R
      linarith [sq_nonneg (Real.exp (-21*δ)-1)]
    · have h1 : (1-Rf)^2 ≤ (1-Real.exp (-21*δ))^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hr)) (sub_le_sub_left hrl _) _
      unfold R
      nlinarith only [h1,sq_nonneg (Real.exp δ-1)]
  have hB' : (Bf-1)^2 ≤ R δ := by
    by_cases hr : 1 ≤ Bf
    · have h1 : (Bf-1)^2 ≤ (Real.exp δ-1)^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hr) (sub_le_sub_right hbu _) _
      unfold R
      linarith [sq_nonneg (Real.exp (-21*δ)-1)]
    · have h1 : (1-Bf)^2 ≤ (1-Real.exp (-21*δ))^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hr)) (sub_le_sub_left hbl _) _
      unfold R
      nlinarith only [h1,sq_nonneg (Real.exp δ-1)]
  linarith

theorem strict_from_logs {W : Graphon} {r : ℝ}
    (hx : (profile W).x ∈ Ioo (-1:ℝ) 1)
    (ha : 0 < (profile W).a) (hb : 0 < (profile W).b)
    (hr : redLog (profile W) r < 0) (hB : blueLog (profile W) r < 0) :
    strict (profile W).x (A (profile W)) (B (profile W)) r := by
  exact ⟨by rw [red_exp_log hx ha]; exact Real.exp_lt_one_iff.mpr hr,
     by rw [blue_exp_log hx hb]; exact Real.exp_lt_one_iff.mpr hB⟩

theorem approximated_corner (ρ : ℝ) (hρ : 1 < ρ ∧ ρ < R) :
    ∃ C > 0, ∃ δ0 > 0, ∀ δ ∈ Ioc 0 δ0, ∀ W : Graphon, ∀ r ∈ Icc 1 ρ,
      (profile W).x ∈ Icc (1/10:ℝ) (1/3) →
      red (profile W).x (A (profile W)) r ≤ Real.exp δ →
      blue (profile W).x (B (profile W)) r ≤ Real.exp δ →
      ∃ r', feasible r' ∧ |r'-r| ≤ C*δ := by
  obtain ⟨Ct,hCt,e0,he,b,hb,hd⟩ := uniform_descent_tube
  obtain ⟨δ1,hδ1,hres⟩ := positive_small_residual e0 he
  let C := max 20 (100*Ct)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ)<20) (le_max_left _ _)
  let δ0 := min δ1 (min (b/100) (min (1/C) ((R-ρ)/C)))
  have hδ0 : 0 < δ0 := lt_min hδ1 (lt_min (div_pos hb (by norm_num))
    (lt_min (div_pos zero_lt_one hC) (div_pos (sub_pos.mpr hρ.2) hC)))
  refine ⟨C,hC,δ0,hδ0,?_⟩
  intro δ hδ W r hr hx hR hB
  have h0d : 0 < δ := hδ.1
  have hδ1' : δ ≤ δ1 := hδ.2.trans (min_le_left _ _)
  have hbd : δ ≤ b/100 := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcd : C*δ ≤ 1 := by
    have := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 this
  have hrd : C*δ ≤ R-ρ := by
    have := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 this
  let x := (profile W).x
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hw := log_widths hx
  have hδ20 : 20*δ ≤ C*δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.1.le
  by_cases hRs : red x (A (profile W)) r ≤ Real.exp (-21*δ)
  · let r' := r+20*δ
    have hr' : r' ∈ Icc 0 R := ⟨by dsimp [r']; linarith [hr.1],by dsimp [r']; linarith [hr.2,hδ20,hrd]⟩
    refine ⟨r',⟨hr',W,hx, ?_, ?_⟩, ?_⟩
    · rw [show r'=r+20*δ by rfl,red_shift hx']
      apply (mul_le_mul_of_nonneg_right hRs (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hw.1.2 (show 0 ≤ 20*δ by positivity),hδ.1]
    · rw [show r'=r+20*δ by rfl,blue_shift hx']
      apply (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hw.2.1 (show 0 ≤ 20*δ by positivity)]
    · rw [show r'-r = 20*δ by dsimp [r']; ring, abs_of_nonneg (by positivity)]
      exact hδ20
  by_cases hBs : blue x (B (profile W)) r ≤ Real.exp (-21*δ)
  · let r' := r+ -(20*δ)
    have hr' : r' ∈ Icc 0 R := ⟨by dsimp [r']; linarith [hr.1],by dsimp [r']; linarith [hr.2,hδ.1,hρ.2]⟩
    refine ⟨r',⟨hr',W,hx, ?_, ?_⟩, ?_⟩
    · rw [show r'=r+ -(20*δ) by rfl,red_shift hx']
      apply (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hw.1.1 (show 0 ≤ 20*δ by positivity)]
    · rw [show r'=r+ -(20*δ) by rfl,blue_shift hx']
      apply (mul_le_mul_of_nonneg_right hBs (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hw.2.2 (show 0 ≤ 20*δ by positivity),hδ.1]
    · rw [show r'-r = -(20*δ) by dsimp [r']; ring, abs_neg, abs_of_nonneg (by positivity)]
      exact hδ20
  let z := mkState W r
  let v := 100*δ
  have hz := mkState_mem W (show r ∈ Icc 0 R from ⟨by linarith [hr.1],hr.2.trans hρ.2.le⟩) hx
  have hzr : residual z < e0 :=
    hres δ ⟨hδ.1.le,hδ1'⟩ _ _ (le_of_not_ge hRs) hR (le_of_not_ge hBs) hB
  have hv : v ∈ Icc 0 b := ⟨by dsimp [v]; positivity,by dsimp [v]; linarith⟩
  have hh := hd z hz hzr v hv
  have hv1 : v < 1 := hh.1.2.2.1
  let W' := rescale W v ⟨hv.1,hv1.le⟩
  let r' := r+stateTilt z*v
  have hWP : profile W' = scale (profile W) v := profile_rescale W _
  have hxx : (profile W').x ∈ Ioo (0:ℝ) 1 := by
    rw [hWP]
    exact ⟨hh.1.2.2.2.1,hh.1.2.2.2.2.1⟩
  have ha : 0 < (profile W).a := hh.1.1.2.2.1
  have ha' : 0 < (profile W').a := by rw [hWP]; exact mul_pos (pow_pos (sub_pos.mpr hv1) _) ha
  have hb' : 0 < (profile W').b := by rw [hWP]; exact hh.1.2.2.2.2.2.1
  have hb0 : 0 < (profile W).b := hh.1.1.2.2.2
  have hrLog : redLog (profile W) r ≤ δ := Real.exp_le_exp.mp ((red_exp_log hx' ha).symm ▸ hR)
  have hbLog : blueLog (profile W) r ≤ δ := Real.exp_le_exp.mp ((blue_exp_log hx' hb0).symm ▸ hB)
  have hrV : redLog (profile W') r' < 0 := by
    rw [hWP]
    have hR' : redLog (scale (profile W) v) r' ≤ redLog (profile W) r-v/50 := hh.2.2.1
    linarith only [hR',hrLog,h0d,show v=100*δ from rfl]
  have hbV : blueLog (profile W') r' < 0 := by
    rw [hWP]
    have hB' : blueLog (scale (profile W) v) r' ≤ blueLog (profile W) r-v/50 := hh.2.2.2
    linarith only [hB',hbLog,h0d,show v=100*δ from rfl]
  have hstrict := strict_from_logs ⟨by linarith [hxx.1],hxx.2⟩ ha' hb' hrV hbV
  have hwk : weak (profile W').x (A (profile W')) (B (profile W')) r' := ⟨hstrict.1.le,hstrict.2.le⟩
  have hchange : |r'-r| ≤ C*δ := by
    rw [show r'-r=stateTilt z*v by unfold r'; ring, abs_mul,abs_of_nonneg hv.1]
    calc
      _ ≤ Ct*v := mul_le_mul_of_nonneg_right hh.2.1.le hv.1
      _ = (100*Ct)*δ := by dsimp [v]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.1.le
  have hrt : r' ∈ Icc 0 R := by
    have hdiff := abs_le.mp hchange
    exact ⟨by linarith [hdiff.1,hr.1],by linarith [hdiff.2,hr.2]⟩
  have hxmid : (profile W').x ∈ Icc (1/10:ℝ) (1/3) := by
    constructor
    · by_contra! hbad
      exact small_weak_excluded ⟨hxx.1,hbad.le⟩ hrt (goodman W') hwk
    · rw [hWP]
      change (1-v)*(1+x)-1 ≤ (1:ℝ)/3
      nlinarith only [mul_nonneg hv.1 (show 0 ≤ 1+x by linarith [hx.1]),hx.2]
  exact ⟨r',⟨hrt,W',hxmid,hwk⟩,hchange⟩

#print axioms approximated_corner
end
end OSP.LeeNoel
