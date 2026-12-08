import WeightedSidonPressure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
open Set
namespace OSP.WeightedSidon

noncomputable def phaseG (z : ℝ) : ℝ := 2*z/(1+z)-Real.log (1+z)

lemma phaseG_zero : phaseG 0=0 := by norm_num [phaseG]
lemma phaseG_two : 0<phaseG 2 := by
  have h1 : Real.log (3:ℝ)<Real.log ((4/3:ℝ)^4) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4/3 by norm_num)
  unfold phaseG
  norm_num at *
  linarith

lemma phaseG_fifteen : phaseG 15<0 := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    (show (2:ℝ)⁻¹≠1 by norm_num)
  rw [Real.log_inv] at h
  have hh : Real.log (16:ℝ)=4*Real.log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  unfold phaseG
  norm_num at *
  linarith

lemma phaseG_deriv (x : ℝ) (hx : x≠-1) :
    HasDerivAt phaseG ((1-x)/(1+x)^2) x := by
  have h : 1+x≠0 := by intro h; apply hx; linarith
  have hn : HasDerivAt (fun y : ℝ => 2*y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hd : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hf := (hn.div hd h).sub (hd.log h)
  apply hf.congr_deriv
  field_simp
  ring

lemma phaseG_continuous (a : ℝ) (ha : 0≤a) :
    ContinuousWithinAt phaseG (Set.Ici 0) a :=
  (phaseG_deriv a (by linarith)).continuousAt.continuousWithinAt

lemma phaseG_rise : StrictMonoOn phaseG (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · intro x hx
    exact (phaseG_deriv x (by have hh := hx.1; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(phaseG_deriv x (by have hh := hx.1; linarith)).deriv]
    exact div_pos (by have hh := hx.2; linarith) (sq_pos_of_pos (by have hh := hx.1; linarith))

lemma phaseG_fall : StrictAntiOn phaseG (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici ..)
  · intro x hx
    exact (phaseG_deriv x (by have hh : 1≤x := hx; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(phaseG_deriv x (by have hh : 1<x := hx; linarith)).deriv]
    exact div_neg_of_neg_of_pos (by have hh : 1<x := hx; linarith)
      (sq_pos_of_pos (by have hh : 1<x := hx; linarith))

theorem unique_phase_root :
    ∃! z : ℝ, 0<z ∧ phaseG z=0 := by
  have hcont : ContinuousOn phaseG (Set.Icc 2 15) := by
    intro x hx
    exact (phaseG_deriv x (by have hh := hx.1; linarith)).continuousAt.continuousWithinAt
  have h0 : (0:ℝ)∈Set.Icc (phaseG 15) (phaseG 2) := ⟨phaseG_fifteen.le,phaseG_two.le⟩
  obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc' (by norm_num) hcont h0
  have h2 : 2<z := by
    have hh := hz.1
    by_contra! hz'
    have he : z=2 := le_antisymm hz' hh
    rw [he] at hgz
    linarith [phaseG_two]
  refine ⟨z,⟨by linarith,hgz⟩,?_⟩
  rintro y ⟨hyp,hyg⟩
  by_cases hy1 : y≤1
  · have h := phaseG_rise (show (0:ℝ)∈Set.Icc 0 1 by norm_num) ⟨hyp.le,hy1⟩ hyp
    rw [phaseG_zero,hyg] at h
    exact (lt_irrefl 0 h).elim
  · exact phaseG_fall.injOn (by change 1≤y; linarith)
      (by change 1≤z; linarith) (hyg.trans hgz.symm)

lemma phase_root_gt_two {z : ℝ} (hz : 0<z) (hh : phaseG z=0) : 2<z := by
  by_contra! hn
  by_cases h1 : z≤1
  · have h := phaseG_rise (show (0:ℝ)∈Set.Icc 0 1 by norm_num) ⟨hz.le,h1⟩ hz
    rw [phaseG_zero,hh] at h
    exact (lt_irrefl 0 h).elim
  · have hf : 1≤z := by linarith
    by_cases he : z=2
    · rw [he] at hh
      linarith [phaseG_two]
    · have h2 : z<2 := lt_of_le_of_ne hn he
      have h := phaseG_fall hf (show 1≤(2:ℝ) by norm_num) h2
      linarith [phaseG_two]

lemma phase_sign_pos {z x : ℝ} (hz : 0<z) (hgz : phaseG z=0)
    (h0 : 0<x) (hx : x<z) : 0<phaseG x := by
  by_cases h1 : x≤1
  · have h := phaseG_rise (show (0:ℝ)∈Set.Icc 0 1 by norm_num) ⟨h0.le,h1⟩ h0
    simpa only [phaseG_zero] using h
  · have hz2 := phase_root_gt_two hz hgz
    have h := phaseG_fall (show 1≤x by linarith) (show 1≤z by linarith) hx
    simpa only [hgz] using h

lemma phase_sign_neg {z x : ℝ} (hz : 0<z) (hgz : phaseG z=0) (hx : z<x) :
    phaseG x<0 := by
  have hz2 := phase_root_gt_two hz hgz
  have h := phaseG_fall (show 1≤z by linarith) (show 1≤x by linarith) hx
  simpa only [hgz] using h

noncomputable def continuousWidth (c s : ℝ) : ℝ := Real.log (1+c*s^2)/s

lemma continuousWidth_deriv (c s : ℝ) (hc : 0<c) (hs : 0<s) :
    HasDerivAt (continuousWidth c) (phaseG (c*s^2)/s^2) s := by
  have h1 : HasDerivAt (fun y : ℝ => 1+c*y^2) (c*(2*s)) s := by
    simpa using (((hasDerivAt_id s).pow 2).const_mul c).const_add 1
  have hp : 1+c*s^2≠0 := by positivity
  have h := (h1.log hp).div (hasDerivAt_id s) hs.ne'
  apply h.congr_deriv
  simp only [id]
  unfold phaseG
  field_simp

lemma width_eq_continuous (c : ℝ) (a : ℕ) : widthScore a c=continuousWidth c (Real.sqrt a) := by
  unfold widthScore continuousWidth
  rw [Real.sq_sqrt (Nat.cast_nonneg a),mul_comm c]

lemma continuous_rise (c z : ℝ) (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0) :
    StrictMonoOn (continuousWidth c) (Set.Ioc 0 (Real.sqrt (z/c))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (continuousWidth_deriv c x hc hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hs0 : 0<Real.sqrt (z/c) := by positivity
    have hsq := Real.sq_sqrt (show 0≤z/c by positivity)
    have h2 : x^2<(Real.sqrt (z/c))^2 := pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (2:ℕ)≠0)
    rw [(continuousWidth_deriv c x hc hx.1).deriv]
    apply div_pos _ (sq_pos_of_pos hx.1)
    apply phase_sign_pos hz hgz (mul_pos hc (sq_pos_of_pos hx.1))
    rw [hsq,lt_div_iff₀ hc] at h2
    nlinarith

lemma continuous_fall (c z : ℝ) (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0) :
    StrictAntiOn (continuousWidth c) (Set.Ici (Real.sqrt (z/c))) := by
  have hs0 : 0<Real.sqrt (z/c) := by positivity
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    exact (continuousWidth_deriv c x hc (hs0.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxp : 0<x := hs0.trans hx
    have hsq := Real.sq_sqrt (show 0≤z/c by positivity)
    have h2 : (Real.sqrt (z/c))^2<x^2 := pow_lt_pow_left₀ hx hs0.le (by decide : (2:ℕ)≠0)
    rw [(continuousWidth_deriv c x hc hxp).deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hxp)
    apply phase_sign_neg hz hgz
    rw [hsq,div_lt_iff₀ hc] at h2
    nlinarith

#print axioms unique_phase_root
#print axioms continuous_rise
#print axioms continuous_fall

lemma width_rise_below {c z : ℝ} (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0)
    {a b : ℕ} (ha : 0<a) (hab : a<b) (hbz : (b:ℝ)≤z/c) :
    widthScore a c<widthScore b c := by
  rw [width_eq_continuous, width_eq_continuous]
  have ha0 : 0<Real.sqrt (a:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ha)
  have hab' : Real.sqrt (a:ℝ)<Real.sqrt (b:ℝ) := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hab)
  have hb0 := ha0.trans hab'
  have hbz' := Real.sqrt_le_sqrt hbz
  exact continuous_rise c z hc hz hgz ⟨ha0,hab'.le.trans hbz'⟩ ⟨hb0,hbz'⟩ hab'

lemma width_fall_above {c z : ℝ} (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0)
    {a b : ℕ} (haz : z/c≤(a:ℝ)) (hab : a<b) :
    widthScore b c<widthScore a c := by
  rw [width_eq_continuous, width_eq_continuous]
  have hab' : Real.sqrt (a:ℝ)<Real.sqrt (b:ℝ) := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hab)
  have haz' := Real.sqrt_le_sqrt haz
  exact continuous_fall c z hc hz hgz haz' (haz'.trans hab'.le) hab'

lemma interval_width_candidates {c z : ℝ} (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0)
    {a : ℕ} (ha : 0<a) (h0 : (a:ℝ)≤z/c) (h1 : z/c≤(a:ℝ)+1) :
    ∀ b : ℕ, 0<b → b≠a → b≠a+1 →
      widthScore b c<max (widthScore a c) (widthScore (a+1) c) := by
  intro b hb hba hba'
  by_cases hh : b<a
  · exact (width_rise_below hc hz hgz hb hh h0).trans_le (le_max_left ..)
  · have hab : a+1<b := by omega
    have h1' : z/c≤((a+1:ℕ):ℝ) := by exact_mod_cast h1
    exact (width_fall_above hc hz hgz h1' hab).trans_le (le_max_right ..)

lemma widthScore_deriv (a : ℕ) (ha : 0<a) (c : ℝ) (hc : 0<c) :
    HasDerivAt (widthScore a) (Real.sqrt a/(1+(a:ℝ)*c)) c := by
  have h : HasDerivAt (fun t : ℝ => 1+(a:ℝ)*t) (a:ℝ) c := by
    simpa using ((hasDerivAt_id c).const_mul (a:ℝ)).const_add 1
  have hP : 0<1+(a:ℝ)*c := by positivity
  have hs : 0<Real.sqrt (a:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ha)
  have hr := (h.log hP.ne').div_const (Real.sqrt (a:ℝ))
  apply hr.congr_deriv
  field_simp
  have hsq := Real.sq_sqrt (Nat.cast_nonneg a : (0:ℝ)≤a)
  nlinarith

noncomputable def adjacentDiff (a : ℕ) (c : ℝ) := widthScore a c-widthScore (a+1) c

lemma adjacentDiff_pos_derivative (a : ℕ) (ha : 0<a) (c : ℝ) (hc : 0<c)
    (hLam : 1<c*Real.sqrt a*Real.sqrt (a+1:ℕ)) : 0<deriv (adjacentDiff a) c := by
  have h := (widthScore_deriv a ha c hc).sub (widthScore_deriv (a+1) (by omega) c hc)
  rw [show deriv (adjacentDiff a) c=_ from h.deriv]
  let x := Real.sqrt (a:ℝ)
  let y := Real.sqrt ((a+1:ℕ):ℝ)
  have hx : x^2=a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hy : y^2=(a:ℝ)+1 := by
    calc
      _ = ((a+1:ℕ):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      _ = _ := by norm_cast
  have hxy : x<y := Real.sqrt_lt_sqrt (Nat.cast_nonneg a) (by exact_mod_cast Nat.lt_succ_self a)
  have hxp : 0<x := Real.sqrt_pos.2 (by exact_mod_cast ha)
  have hyp : 0<y := hxp.trans hxy
  have hp : 0<(y-x)*(c*x*y-1) := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hLam)
  change 0<x/(1+(a:ℝ)*c)-y/(1+((a+1:ℕ):ℝ)*c)
  rw [sub_pos]
  have h1 : 0<1+(a:ℝ)*c := by positivity
  have h2 : 0<1+((a+1:ℕ):ℝ)*c := by positivity
  apply (div_lt_div_iff₀ h2 h1).mpr
  change y*(1+(a:ℝ)*c)<x*(1+((a+1:ℕ):ℝ)*c)
  rw [←hx,show ((a+1:ℕ):ℝ)=y^2 by exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm]
  nlinarith

lemma phase_interval_adjacent_rise {z : ℝ} (hz : 2<z) (a : ℕ) (ha : 0<a) :
    StrictMonoOn (adjacentDiff a) (Set.Icc (z/(a+1:ℕ)) (z/a)) := by
  have hA : (0:ℝ)<a := by exact_mod_cast ha
  have hA1 : (0:ℝ)<(a+1:ℕ) := by positivity
  have h0 : 0<z/((a+1:ℕ):ℝ) := by positivity
  have hS : 0<Real.sqrt (a:ℝ) := by positivity
  have hS' : 0<Real.sqrt ((a+1:ℕ):ℝ) := by positivity
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · intro c hc
    have hcp := h0.trans_le hc.1
    exact ((widthScore_deriv a ha c hcp).sub (widthScore_deriv (a+1) (by omega) c hcp)).continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Icc] at hc
    have hcp := h0.trans hc.1
    apply adjacentDiff_pos_derivative a ha c hcp
    have hsq : (Real.sqrt (a:ℝ)*Real.sqrt ((a+1:ℕ):ℝ))^2=(a:ℝ)*((a+1:ℕ):ℝ) := by
      rw [mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hA1.le]
    have hAs : (1:ℝ)≤a := by exact_mod_cast ha
    have hb : ((a+1:ℕ):ℝ) < 2*(Real.sqrt (a:ℝ)*Real.sqrt ((a+1:ℕ):ℝ)) := by
      have hh : ((a+1:ℕ):ℝ)^2 < (2*(Real.sqrt (a:ℝ)*Real.sqrt ((a+1:ℕ):ℝ)))^2 := by
        rw [mul_pow,hsq]
        norm_cast
        nlinarith
      by_contra! hle
      exact hh.not_ge (pow_le_pow_left₀ (by positivity) hle 2)
    have h1 := (div_lt_iff₀ hA1).mp hc.1
    have h2 : ((a+1:ℕ):ℝ) < c*((a+1:ℕ):ℝ)*(Real.sqrt (a:ℝ)*Real.sqrt ((a+1:ℕ):ℝ)) :=
      hb.trans (mul_lt_mul_of_pos_right (hz.trans h1) (mul_pos hS hS'))
    have h3 : ((a+1:ℕ):ℝ)*1 <
        ((a+1:ℕ):ℝ)*(c*Real.sqrt (a:ℝ)*Real.sqrt ((a+1:ℕ):ℝ)) := by nlinarith
    by_contra! hh
    exact h3.not_ge (mul_le_mul_of_nonneg_left hh hA1.le)

#print axioms adjacentDiff_pos_derivative

def WidthWinner (c : ℝ) (a : ℕ) : Prop :=
  0<a ∧ ∀ b : ℕ, 0<b → widthScore b c≤widthScore a c

lemma widthWinner_local_branch {c z : ℝ} (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0)
    {a : ℕ} (ha : 0<a) (h0 : (a:ℝ)≤z/c) (h1 : z/c≤(a:ℝ)+1) :
    (WidthWinner c a ↔ 0≤adjacentDiff a c) ∧
    (WidthWinner c (a+1) ↔ adjacentDiff a c≤0) := by
  have ho := interval_width_candidates hc hz hgz ha h0 h1
  constructor
  · constructor
    · intro h
      have h' := h.2 (a+1) (by omega)
      unfold adjacentDiff
      linarith
    · intro h
      unfold adjacentDiff at h
      have h' : widthScore (a+1) c≤widthScore a c := by linarith
      refine ⟨ha,?_⟩
      intro b hb
      by_cases hba : b=a
      · simp [hba]
      · by_cases hb' : b=a+1
        · simpa [hb'] using h'
        · have hx := ho b hb hba hb'
          rw [max_eq_left h'] at hx
          exact hx.le
  · constructor
    · intro h
      have h' := h.2 a ha
      unfold adjacentDiff
      linarith
    · intro h
      unfold adjacentDiff at h
      have h' : widthScore a c≤widthScore (a+1) c := by linarith
      refine ⟨by omega,?_⟩
      intro b hb
      by_cases hba : b=a
      · simpa [hba] using h'
      · by_cases hb' : b=a+1
        · simp [hb']
        · have hx := ho b hb hba hb'
          rw [max_eq_right h'] at hx
          exact hx.le

lemma width_pair_is_adjacent {c z : ℝ} (hc : 0<c) (hz : 0<z) (hgz : phaseG z=0)
    {a b : ℕ} (hab : a<b) (ha : WidthWinner c a) (hb : WidthWinner c b) :
    b=a+1 ∧ (a:ℝ)<z/c ∧ z/c<(b:ℝ) := by
  have h0 : (a:ℝ)<z/c := by
    by_contra! hh
    exact (width_fall_above hc hz hgz hh hab).not_ge (hb.2 a ha.1)
  have h1 : z/c<(b:ℝ) := by
    by_contra! hh
    exact (width_rise_below hc hz hgz ha.1 hab hh).not_ge (ha.2 b hb.1)
  refine ⟨?_,h0,h1⟩
  by_contra! hh
  have h2 : a+1<b := by omega
  by_cases ht : ((a+1:ℕ):ℝ)≤z/c
  · exact (width_rise_below hc hz hgz ha.1 (Nat.lt_succ_self a) ht).not_ge
      (ha.2 (a+1) (by omega))
  · exact (width_fall_above hc hz hgz (le_of_lt (lt_of_not_ge ht)) h2).not_ge
      (hb.2 (a+1) (by omega))

theorem unique_width_transition {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a) :
    ∃! c : ℝ, c∈Set.Ioo (z/(a+1:ℕ)) (z/a) ∧ adjacentDiff a c=0 := by
  have hz2 := phase_root_gt_two hz hgz
  let l := z/((a+1:ℕ):ℝ)
  let u := z/(a:ℝ)
  have hA : (0:ℝ)<a := by exact_mod_cast ha
  have hA' : (0:ℝ)<(a+1:ℕ) := by positivity
  have hl0 : 0<l := by positivity
  have hu0 : 0<u := by positivity
  have hlu : l<u := div_lt_div_of_pos_left hz hA (by exact_mod_cast Nat.lt_succ_self a)
  have hlEq : z/l=((a+1:ℕ):ℝ) := by dsimp [l]; field_simp
  have huEq : z/u=(a:ℝ) := by dsimp [u]; field_simp
  have hlD : adjacentDiff a l<0 := by
    unfold adjacentDiff
    have h := width_rise_below hl0 hz hgz ha (Nat.lt_succ_self a) hlEq.ge
    linarith
  have huD : 0<adjacentDiff a u := by
    unfold adjacentDiff
    have h := width_fall_above hu0 hz hgz huEq.le (Nat.lt_succ_self a)
    linarith
  have hcont : ContinuousOn (adjacentDiff a) (Set.Icc l u) := by
    intro x hx
    have hp := hl0.trans_le hx.1
    exact ((widthScore_deriv a ha x hp).sub
      (widthScore_deriv (a+1) (by omega) x hp)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hxD⟩ := intermediate_value_Icc hlu.le hcont (show (0:ℝ)∈Set.Icc (adjacentDiff a l) (adjacentDiff a u)
    from ⟨hlD.le,huD.le⟩)
  have hxl : l<x := by
    have hlx := hx.1
    by_contra! hh
    have he := le_antisymm hh hlx
    rw [he] at hxD
    linarith
  have hxu : x<u := by
    have hxe := hx.2
    by_contra! hh
    have he := le_antisymm hxe hh
    rw [he] at hxD
    linarith
  refine ⟨x,⟨⟨hxl,hxu⟩,hxD⟩,?_⟩
  rintro y ⟨hy,hyD⟩
  exact (phase_interval_adjacent_rise hz2 a ha).injOn ⟨hy.1.le,hy.2.le⟩ hx (hyD.trans hxD.symm)

noncomputable def transposePoint {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a) : ℝ :=
  Classical.choose (unique_width_transition hz hgz a ha)

lemma transposePoint_spec {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a) :
    transposePoint hz hgz a ha∈Set.Ioo (z/(a+1:ℕ)) (z/a) ∧
    adjacentDiff a (transposePoint hz hgz a ha)=0 :=
  (Classical.choose_spec (unique_width_transition hz hgz a ha)).1

lemma transposePoint_winners {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a) (b : ℕ) :
    WidthWinner (transposePoint hz hgz a ha) b ↔ b=a ∨ b=a+1 := by
  let c := transposePoint hz hgz a ha
  have hca := (transposePoint_spec hz hgz a ha).1
  have hD := (transposePoint_spec hz hgz a ha).2
  have hc : 0<c := (div_pos hz (by positivity)).trans hca.1
  have h0 : (a:ℝ)≤z/c := by
    apply (le_div_iff₀ hc).mpr
    have h := (lt_div_iff₀ (show (0:ℝ)<a by exact_mod_cast ha)).mp hca.2
    nlinarith
  have h1 : z/c≤(a:ℝ)+1 := by
    apply (div_le_iff₀ hc).mpr
    have h := (div_lt_iff₀ (show (0:ℝ)<(a+1:ℕ) by positivity)).mp hca.1
    push_cast at h
    nlinarith
  have hloc := widthWinner_local_branch hc hz hgz ha h0 h1
  have haW := hloc.1.mpr hD.ge
  have haW' := hloc.2.mpr hD.le
  constructor
  · intro hW
    by_contra! hh
    have h := interval_width_candidates hc hz hgz ha h0 h1 b hW.1 hh.1 hh.2
    have h1 := hW.2 a ha
    have h2 := hW.2 (a+1) (by omega)
    exact h.not_ge (max_le h1 h2)
  · intro hh
    rcases hh with rfl | rfl
    · exact haW
    · exact haW'

#print axioms unique_width_transition
#print axioms transposePoint_winners

theorem transpose_local_direction {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a)
    (c : ℝ) (hc : c∈Set.Ioo (z/(a+1:ℕ)) (z/a)) :
    (c<transposePoint hz hgz a ha →
      ∀ b, WidthWinner c b ↔ b=a+1) ∧
    (transposePoint hz hgz a ha<c →
      ∀ b, WidthWinner c b ↔ b=a) := by
  let t := transposePoint hz hgz a ha
  have hs := transposePoint_spec hz hgz a ha
  have hmono := phase_interval_adjacent_rise (phase_root_gt_two hz hgz) a ha
  have hcm : c∈Set.Icc (z/(a+1:ℕ)) (z/a) := ⟨hc.1.le,hc.2.le⟩
  have htm : t∈Set.Icc (z/(a+1:ℕ)) (z/a) := ⟨hs.1.1.le,hs.1.2.le⟩
  have hcp : 0<c := (div_pos hz (by positivity)).trans hc.1
  have h0 : (a:ℝ)≤z/c := by
    apply (le_div_iff₀ hcp).mpr
    have h := (lt_div_iff₀ (show (0:ℝ)<a by exact_mod_cast ha)).mp hc.2
    nlinarith
  have h1 : z/c≤(a:ℝ)+1 := by
    apply (div_le_iff₀ hcp).mpr
    have h := (div_lt_iff₀ (show (0:ℝ)<(a+1:ℕ) by positivity)).mp hc.1
    push_cast at h
    nlinarith
  have hloc := widthWinner_local_branch hcp hz hgz ha h0 h1
  have aux (b : ℕ) (hB : WidthWinner c b) : b=a ∨ b=a+1 := by
    by_contra! hh
    have h := interval_width_candidates hcp hz hgz ha h0 h1 b hB.1 hh.1 hh.2
    exact h.not_ge (max_le (hB.2 a ha) (hB.2 (a+1) (by omega)))
  constructor
  · intro h b
    have hDs := hmono hcm htm h
    have hD : adjacentDiff a c<0 := by simpa only [show adjacentDiff a t=0 from hs.2] using hDs
    constructor
    · intro hB
      rcases aux b hB with rfl | hh
      · exact ((hloc.1.mp hB).not_gt hD).elim
      · exact hh
    · rintro rfl
      exact hloc.2.mpr hD.le
  · intro h b
    have hDs := hmono htm hcm h
    have hD : 0<adjacentDiff a c := by simpa only [show adjacentDiff a t=0 from hs.2] using hDs
    constructor
    · intro hB
      rcases aux b hB with hh | rfl
      · exact hh
      · exact ((hloc.2.mp hB).not_gt hD).elim
    · rintro rfl
      exact hloc.1.mpr hD.le

theorem two_winners_iff_transition {z c : ℝ} (hz : 0<z) (hgz : phaseG z=0) (hc : 0<c) :
    (∃ a b : ℕ, a<b ∧ WidthWinner c a ∧ WidthWinner c b) ↔
      ∃ (a : ℕ) (ha : 0<a), c=transposePoint hz hgz a ha := by
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    obtain ⟨rfl,h0,h1⟩ := width_pair_is_adjacent hc hz hgz hab ha hb
    have hLow : z/((a+1:ℕ):ℝ)<c := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ hc).mp h1
      simpa [mul_comm] using h
    have hHigh : c<z/(a:ℝ) := by
      apply (lt_div_iff₀ (by exact_mod_cast ha.1)).mpr
      have h := (lt_div_iff₀ hc).mp h0
      simpa [mul_comm] using h
    have hm := ha.2 (a+1) hb.1
    have hp := hb.2 a ha.1
    have hD : adjacentDiff a c=0 := by unfold adjacentDiff; linarith
    refine ⟨a,ha.1,?_⟩
    exact (Classical.choose_spec (unique_width_transition hz hgz a ha.1)).2 c ⟨⟨hLow,hHigh⟩,hD⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,a+1,Nat.lt_succ_self a,
      (transposePoint_winners hz hgz a ha a).mpr (Or.inl rfl),
      (transposePoint_winners hz hgz a ha (a+1)).mpr (Or.inr rfl)⟩

theorem transitions_accumulate_only_at_zero {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) :
    ∀ eps : ℝ, 0<eps → ∃ N : ℕ, ∀ (a : ℕ) (ha : 0<a), N≤a →
        0<transposePoint hz hgz a ha ∧ transposePoint hz hgz a ha<eps := by
  intro eps he
  obtain ⟨N,hN⟩ := exists_nat_gt (z/eps)
  refine ⟨N,?_⟩
  intro a ha hna
  have hspec := (transposePoint_spec hz hgz a ha).1
  have hn := hN.trans_le (show (N:ℝ)≤a by exact_mod_cast hna)
  have hc : z/(a:ℝ)<eps := by
    have hh := (div_lt_iff₀ he).mp hn
    apply (div_lt_iff₀ (show (0:ℝ)<a by exact_mod_cast ha)).mpr
    simpa [mul_comm] using hh
  exact ⟨(div_pos hz (by positivity)).trans hspec.1,hspec.2.trans hc⟩

theorem transition_slopes_strict_jump {z : ℝ} (hz : 0<z) (hgz : phaseG z=0)
    {a : ℕ} (ha : 0<a) :
    let c := transposePoint hz hgz a ha
    let slope (m : ℕ) := c*Real.sqrt m/(1+(m:ℝ)*c)
    (HasDerivAt (fun h : ℝ => widthScore (a+1) (c*Real.exp h)) (slope (a+1)) 0) ∧
    (HasDerivAt (fun h : ℝ => widthScore a (c*Real.exp h)) (slope a) 0) ∧ slope (a+1)<slope a := by
  dsimp only
  let c := transposePoint hz hgz a ha
  have hci := (transposePoint_spec hz hgz a ha).1
  have hcp : 0<c := (div_pos hz (by positivity)).trans hci.1
  let slope (m : ℕ) := c*Real.sqrt m/(1+(m:ℝ)*c)
  have hder (m : ℕ) (hm : 0<m) :
      HasDerivAt (fun h : ℝ => widthScore m (c*Real.exp h)) (slope m) 0 := by
    have hh : HasDerivAt (fun h : ℝ => c*Real.exp h) c 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul c
    have hf : HasDerivAt (widthScore m) (Real.sqrt m/(1+(m:ℝ)*c)) (c*Real.exp 0) := by
      simpa using widthScore_deriv m hm c hcp
    have hC := hf.comp 0 hh
    apply hC.congr_deriv
    dsimp [slope]
    ring
  have hpos : 0<deriv (adjacentDiff a) c := by
    have hmono := phase_interval_adjacent_rise (phase_root_gt_two hz hgz) a ha
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have hA1 : (0:ℝ)<(a+1:ℕ) := by positivity
    have hS : 0<Real.sqrt (a:ℝ) := by positivity
    have hS' : 0<Real.sqrt ((a+1:ℕ):ℝ) := by positivity
    apply adjacentDiff_pos_derivative a ha c hcp
    let p := Real.sqrt (a:ℝ)*Real.sqrt ((a+1:ℕ):ℝ)
    have hp : 0<p := mul_pos hS hS'
    have hsq : p^2=(a:ℝ)*((a+1:ℕ):ℝ) := by dsimp [p]; rw [mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hA1.le]
    have hAs : (1:ℝ)≤a := by exact_mod_cast ha
    have hbb : ((a+1:ℕ):ℝ)<2*p := by
      have hs : ((a+1:ℕ):ℝ)^2<(2*p)^2 := by rw [mul_pow,hsq]; norm_cast; nlinarith
      by_contra! hh
      exact hs.not_ge (pow_le_pow_left₀ (by positivity) hh 2)
    have hl := (div_lt_iff₀ hA1).mp hci.1
    have h := hbb.trans (mul_lt_mul_of_pos_right ((phase_root_gt_two hz hgz).trans hl) hp)
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn hA1.le
    dsimp [p] at *
    nlinarith only [h,hh]
  have hs := (widthScore_deriv a ha c hcp).sub (widthScore_deriv (a+1) (by omega) c hcp)
  rw [show deriv (adjacentDiff a) c=_ from hs.deriv] at hpos
  have hJ : slope (a+1)<slope a := by
    unfold slope
    have hh := mul_pos hcp hpos
    rw [mul_sub] at hh
    simp only [←mul_div_assoc] at hh
    linarith only [hh]
  exact ⟨hder (a+1) (by omega),hder a ha,hJ⟩

#print axioms two_winners_iff_transition
#print axioms transition_slopes_strict_jump
end OSP.WeightedSidon
