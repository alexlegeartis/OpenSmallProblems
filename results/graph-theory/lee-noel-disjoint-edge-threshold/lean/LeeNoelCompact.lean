import LeeNoelScale
import Mathlib.Topology.Order.Compact
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

/-- Squared residual vanishing on a compact set is uniformly separated from zero outside
any open neighborhood of its zero locus. -/
theorem compact_zero_margin {X : Type*} [TopologicalSpace X] {K G : Set X}
    (hK : IsCompact K) (hG : IsOpen G) (f : X → ℝ) (hf : ContinuousOn f K)
    (hpos : ∀ x ∈ K, 0 ≤ f x) (hzero : ∀ x ∈ K, f x = 0 → x ∈ G) :
    ∃ e > 0, ∀ x ∈ K, f x < e → x ∈ G := by
  by_cases h : (K \ G).Nonempty
  · have hc := hK.diff hG
    obtain ⟨m,hm,hmin⟩ := hc.exists_isMinOn h (hf.mono diff_subset)
    refine ⟨f m, lt_of_le_of_ne (hpos m hm.1) (Ne.symm fun hz => hm.2 (hzero m hm.1 hz)), ?_⟩
    intro x hx hh
    by_contra hbad
    exact hh.not_ge (hmin ⟨hx,hbad⟩)
  · exact ⟨1,zero_lt_one,fun x hx _ => by by_contra hy; exact h ⟨x,hx,hy⟩⟩

abbrev State := ℝ × ℝ × ℝ × ℝ

def stateZ (z : State) : Profile := ⟨z.1,z.2.2.1,z.2.2.2⟩
def stateRate (z : State) : ℝ := z.2.1

def stateBox : Set State :=
  Icc (1/10:ℝ) (1/3) ×ˢ (Icc 0 R ×ˢ (Icc 0 1 ×ˢ Icc 0 1))

def residual (z : State) : ℝ :=
  (red z.1 (A (stateZ z)) (stateRate z)-1)^2+
  (blue z.1 (B (stateZ z)) (stateRate z)-1)^2

def stateCorner : Set State := stateBox ∩ {z | residual z = 0}

theorem continuous_residual : ContinuousOn residual stateBox := by
  have hp : ∀ z ∈ stateBox, P z.1 ≠ 0 := by
    intro z hz
    unfold P
    exact (show 0 < 1+z.1 from by linarith [hz.1.1]).ne'
  have hq : ∀ z ∈ stateBox, Q z.1 ≠ 0 := by
    intro z hz
    unfold Q
    exact (show 0 < 1-z.1 from by linarith [hz.1.2]).ne'
  have hP : Continuous (fun z : State => P z.1) := by unfold P; fun_prop
  have hQ : Continuous (fun z : State => Q z.1) := by unfold Q; fun_prop
  have hA : Continuous (fun z : State => A (stateZ z)) := by unfold stateZ A; fun_prop
  have hB : Continuous (fun z : State => B (stateZ z)) := by unfold stateZ B; fun_prop
  have hr : Continuous stateRate := by unfold stateRate; fun_prop
  have ha := hP.continuousOn.rpow hr.continuousOn fun z hz => Or.inl (hp z hz)
  have hb := hQ.continuousOn.rpow hr.continuousOn fun z hz => Or.inl (hq z hz)
  exact ((hA.continuousOn.mul ha).sub continuousOn_const).pow 2 |>.add
    (((hB.continuousOn.mul hb).sub continuousOn_const).pow 2)

theorem stateBox_compact : IsCompact stateBox :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem stateCorner_compact : IsCompact stateCorner :=
  stateBox_compact.of_isClosed_subset
    (continuous_residual.preimage_isClosed_of_isClosed stateBox_compact.isClosed
      (isClosed_singleton (x := (0:ℝ)))) inter_subset_left

theorem stateCorner_balanced {z : State} (hz : z ∈ stateCorner) : Balanced (stateZ z) (stateRate z) := by
  have hz0 := hz.2
  change residual z = 0 at hz0
  unfold residual at hz0
  have hred : red z.1 (A (stateZ z)) (stateRate z) = 1 := by
    nlinarith [sq_nonneg (blue z.1 (B (stateZ z)) (stateRate z)-1)]
  have hblue : blue z.1 (B (stateZ z)) (stateRate z) = 1 := by
    nlinarith [sq_nonneg (red z.1 (A (stateZ z)) (stateRate z)-1)]
  have hx : z.1 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩
  have ha := (eq_div_iff (Real.rpow_pos_of_pos (P_pos hx) (stateRate z)).ne').2 hred
  have hb := (eq_div_iff (Real.rpow_pos_of_pos (Q_pos hx) (stateRate z)).ne').2 hblue
  change A (stateZ z) = _ at ha
  change B (stateZ z) = _ at hb
  rw [one_div,← Real.rpow_neg (P_pos hx).le] at ha
  rw [one_div,← Real.rpow_neg (Q_pos hx).le] at hb
  unfold A at ha
  unfold B at hb
  constructor
  · change (stateZ z).a = P z.1 ^ (-stateRate z)/8
    linarith
  · change (stateZ z).b = Q z.1 ^ (-stateRate z)/8
    linarith

def stateTilt (z : State) : ℝ := tilt (stateZ z) (stateRate z)

def stateDomain : Set State := {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < (stateZ z).a ∧ 0 < (stateZ z).b}

theorem stateDomain_open : IsOpen stateDomain := by
  have h : stateDomain = {z : State | 0 < z.1} ∩ {z | z.1 < 1} ∩
    {z | 0 < (stateZ z).a} ∩ {z | 0 < (stateZ z).b} := by ext z; simp [stateDomain, and_assoc]
  rw [h]
  unfold stateZ
  exact (((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))

theorem stateCorner_subset_domain : stateCorner ⊆ stateDomain := by
  intro z hz
  have hbal := stateCorner_balanced hz
  have hP := P_pos (show z.1 ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩)
  have hQ := Q_pos (show z.1 ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩)
  exact ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2],
    by rw [hbal.1]; exact div_pos (Real.rpow_pos_of_pos hP _) (by norm_num),
    by rw [hbal.2]; exact div_pos (Real.rpow_pos_of_pos hQ _) (by norm_num)⟩

theorem continuousAt_stateTilt {z : State} (hz : z ∈ stateDomain) : ContinuousAt stateTilt z := by
  have h1 : (1-p (stateZ z)) ≠ 0 := by unfold p stateZ; dsimp; linarith [hz.2.1]
  have hu : U z.1 ≠ 0 := (U_pos ⟨hz.1,hz.2.1⟩).ne'
  have hq : Q z.1 ≠ 0 := by unfold Q; linarith [hz.2.1]
  have hq' : (1-z.1) ≠ 0 := hq
  have hb : (stateZ z).b ≠ 0 := hz.2.2.2.ne'
  unfold stateTilt tilt D U Q p stateRate stateZ at *
  fun_prop (disch := assumption)

def goodTube (C : ℝ) : Set (State × ℝ) :=
  {y | y.1 ∈ stateDomain ∧ |stateTilt y.1| < C ∧
    y.2 < 1 ∧ 0 < scaleX (stateZ y.1) y.2 ∧ scaleX (stateZ y.1) y.2 < 1 ∧
    0 < scaleB (stateZ y.1) y.2 ∧ dRed (stateZ y.1) (stateRate y.1) (stateTilt y.1) y.2 < -1/50 ∧
    dBlue (stateZ y.1) (stateRate y.1) (stateTilt y.1) y.2 < -1/50}

theorem goodTube_open (C : ℝ) : IsOpen (goodTube C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hd := stateDomain_open.mem_nhds hy.1
  have htilt := (continuousAt_stateTilt hy.1).comp (continuous_fst.continuousAt (x := y))
  have hx : Continuous (fun y : State × ℝ => scaleX (stateZ y.1) y.2) := by
    unfold scaleX stateZ
    fun_prop
  have hb : Continuous (fun y : State × ℝ => scaleB (stateZ y.1) y.2) := by
    unfold scaleB p stateZ
    fun_prop
  have hne1 : 1-y.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.2.2.1.ne)
  have hp : 1+scaleX (stateZ y.1) y.2 ≠ 0 := by linarith [hy.2.2.2.1]
  have hq : 1-scaleX (stateZ y.1) y.2 ≠ 0 := by linarith [hy.2.2.2.2.1]
  have hbb := hy.2.2.2.2.2.1.ne'
  have hr : ContinuousAt (fun y : State × ℝ => dRed (stateZ y.1) (stateRate y.1) (stateTilt y.1) y.2) y := by
    unfold dRed stateRate S P scaleX stateZ at *
    fun_prop (disch := first | assumption | norm_num)
  have hblue : ContinuousAt (fun y : State × ℝ => dBlue (stateZ y.1) (stateRate y.1) (stateTilt y.1) y.2) y := by
    unfold dBlue dB stateRate U Q p scaleX scaleB stateZ at *
    fun_prop (disch := first | assumption | norm_num)
  have hdom : ∀ᶠ z in 𝓝 y, z.1 ∈ stateDomain := continuous_fst.continuousAt.eventually_mem hd
  have h1 : ∀ᶠ z in 𝓝 y, |stateTilt z.1| < C := htilt.abs.eventually_lt continuousAt_const hy.2.1
  have h2 : ∀ᶠ z in 𝓝 y, z.2 < 1 := continuous_snd.continuousAt.eventually_lt continuousAt_const hy.2.2.1
  have h3 : ∀ᶠ z in 𝓝 y, 0 < scaleX (stateZ z.1) z.2 :=
    continuousAt_const.eventually_lt hx.continuousAt hy.2.2.2.1
  have h4 : ∀ᶠ z in 𝓝 y, scaleX (stateZ z.1) z.2 < 1 :=
    hx.continuousAt.eventually_lt continuousAt_const hy.2.2.2.2.1
  have h5 : ∀ᶠ z in 𝓝 y, 0 < scaleB (stateZ z.1) z.2 :=
    continuousAt_const.eventually_lt hb.continuousAt hy.2.2.2.2.2.1
  have h6 := hr.eventually_lt continuousAt_const hy.2.2.2.2.2.2.1
  have h7 := hblue.eventually_lt continuousAt_const hy.2.2.2.2.2.2.2
  filter_upwards [hdom,h1,h2,h3,h4,h5,h6,h7] with z hz h1 h2 h3 h4 h5 h6 h7
  exact ⟨hz,h1,h2,h3,h4,h5,h6,h7⟩

theorem uniform_tube :
    ∃ C > 0, ∃ e > 0, ∃ b > 0, ∀ z ∈ stateBox, residual z < e →
      ∀ v ∈ Icc 0 b, (z,v) ∈ goodTube C := by
  have htilt : ContinuousOn (fun z : State => |stateTilt z|) stateCorner :=
    fun z hz => ((continuousAt_stateTilt (stateCorner_subset_domain hz)).abs).continuousWithinAt
  have hC : ∃ C > 0, ∀ z ∈ stateCorner, |stateTilt z| < C := by
    by_cases h : stateCorner.Nonempty
    · obtain ⟨m, hm, hmax⟩ := stateCorner_compact.exists_isMaxOn h htilt
      exact ⟨|stateTilt m|+1,by positivity,fun z hz => (hmax hz).trans_lt (lt_add_one _)⟩
    · exact ⟨1,zero_lt_one,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨C,hC0,hC⟩ := hC
  have hGood : stateCorner ×ˢ ({0}:Set ℝ) ⊆ goodTube C := by
    intro y hy
    rcases y with ⟨z,v⟩
    rcases hy with ⟨hz,hv⟩
    change v = 0 at hv
    subst v
    have hdom := stateCorner_subset_domain hz
    have hx : (stateZ z).x ∈ Icc ((1:ℝ)/10) (1/3) := hz.1.1
    have hr : stateRate z ∈ Icc 0 R := hz.1.2.1
    have hbal := stateCorner_balanced hz
    have hmargin := tilt_two_margins hx hr hbal
    have hX : scaleX (stateZ z) 0 = z.1 := by simp [scaleX,stateZ]
    have hB : scaleB (stateZ z) 0 = (stateZ z).b := by simp [scaleB]
    refine ⟨hdom,hC z hz,zero_lt_one,by rw [hX]; exact hdom.1,
      by rw [hX]; exact hdom.2.1,by rw [hB]; exact hdom.2.2.2, ?_, ?_⟩
    · rw [dRed_zero]
      rw [show S (stateZ z).x * stateTilt z = S (stateZ z).x * tilt (stateZ z) (stateRate z) by rfl]
      linarith [hmargin.1]
    · rw [dBlue_zero hdom.2.1 hdom.2.2.2.ne']
      change D (stateZ z) (stateRate z) - U (stateZ z).x * tilt (stateZ z) (stateRate z) < _
      linarith [hmargin.2]
  obtain ⟨G,V,hG,hV,hKG,hKV,hGV⟩ := generalized_tube_lemma stateCorner_compact
    isCompact_singleton (goodTube_open C) hGood
  obtain ⟨b', hb', hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hKV (mem_singleton (0:ℝ))))
  obtain ⟨e,he,hnear⟩ := compact_zero_margin stateBox_compact hG residual continuous_residual
    (fun _ _ => by unfold residual; positivity) (fun z hz heq => hKG ⟨hz,heq⟩)
  refine ⟨C,hC0,e,he,b'/2,by positivity,fun z hz hz' v hv => hGV ⟨hnear z hz hz',hsub ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
  linarith [hv.2]

theorem uniform_descent :
    ∃ C > 0, ∃ e > 0, ∃ b > 0, ∀ z ∈ stateBox, residual z < e → ∀ v ∈ Icc 0 b,
      |stateTilt z| < C ∧
      redLog (scale (stateZ z) v) (stateRate z+stateTilt z*v) ≤ redLog (stateZ z) (stateRate z)-v/50 ∧
      blueLog (scale (stateZ z) v) (stateRate z+stateTilt z*v) ≤ blueLog (stateZ z) (stateRate z)-v/50 := by
  obtain ⟨C,hC,e,he,b,hb,h⟩ := uniform_tube
  refine ⟨C,hC,e,he,b,hb, ?_⟩
  intro z hz hzr v hv
  have H (w : ℝ) (hw : w ∈ Icc 0 b) := h z hz hzr w hw
  have hv0 := H v hv
  refine ⟨hv0.2.1, ?_, ?_⟩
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

#print axioms uniform_descent
#print axioms goodTube_open
#print axioms compact_zero_margin
#print axioms stateCorner_compact
#print axioms stateCorner_balanced
end
end OSP.LeeNoel
