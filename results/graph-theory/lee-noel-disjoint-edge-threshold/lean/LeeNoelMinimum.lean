import LeeNoelThreshold
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

def PairBox : Set ((ℝ × ℝ × ℝ) × ℝ) :=
   (Set.range tripleProfile ∩ {z | z.1 ∈ Icc (1/10:ℝ) (1/3)}) ×ˢ Icc 0 R
def feasiblePairs : Set ((ℝ × ℝ × ℝ) × ℝ) :=
   PairBox ∩ {z | weak z.1.1 (8*z.1.2.1) (8*z.1.2.2) z.2}

theorem mem_feasiblePairs_iff (r : ℝ) :
    feasible r ↔ ∃ z ∈ feasiblePairs, z.2 = r := by
  constructor
  · rintro ⟨hr,W,hx,hw⟩
    exact ⟨(tripleProfile W,r),⟨⟨⟨mem_range_self W,hx⟩,hr⟩,hw⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨W,hW⟩ := hz.1.1.1
    refine ⟨hz.1.2,W,?_ ,?_⟩
    · simpa only [tripleProfile] using (show (tripleProfile W).1 ∈ Icc (1/10:ℝ) (1/3) from hW.symm ▸ hz.1.1.2)
    · have he : weak (tripleProfile W).1 (8*(tripleProfile W).2.1) (8*(tripleProfile W).2.2) z.2 := by rw [hW]; exact hz.2
      exact he

theorem feasiblePairs_compact (hc : ProfileCompactInput) : IsCompact feasiblePairs := by
  have hK : IsCompact PairBox := (hc.inter_right (isClosed_Icc.preimage continuous_fst)).prod isCompact_Icc
  have hp (z : (ℝ×ℝ×ℝ)×ℝ) (hz : z ∈ PairBox) : P z.1.1 ≠ 0 := by
    unfold P
    exact (show 0 < 1+z.1.1 from by linarith [hz.1.2.1]).ne'
  have hq (z : (ℝ×ℝ×ℝ)×ℝ) (hz : z ∈ PairBox) : Q z.1.1 ≠ 0 := by
    unfold Q
    exact (show 0 < 1-z.1.1 from by linarith [hz.1.2.2]).ne'
  have hP : Continuous (fun z : (ℝ×ℝ×ℝ)×ℝ => P z.1.1) := by unfold P; fun_prop
  have hQ : Continuous (fun z : (ℝ×ℝ×ℝ)×ℝ => Q z.1.1) := by unfold Q; fun_prop
  have hA : Continuous (fun z : (ℝ×ℝ×ℝ)×ℝ => 8*z.1.2.1) := by fun_prop
  have hB : Continuous (fun z : (ℝ×ℝ×ℝ)×ℝ => 8*z.1.2.2) := by fun_prop
  have hR := hA.continuousOn.mul (hP.continuousOn.rpow continuous_snd.continuousOn fun z hz => Or.inl (hp z hz))
  have hS := hB.continuousOn.mul (hQ.continuousOn.rpow continuous_snd.continuousOn fun z hz => Or.inl (hq z hz))
  have hRc := hR.preimage_isClosed_of_isClosed hK.isClosed (t := Iic (1:ℝ)) isClosed_Iic
  have hSc := hS.preimage_isClosed_of_isClosed hK.isClosed (t := Iic (1:ℝ)) isClosed_Iic
  apply hK.of_isClosed_subset _ inter_subset_left
  convert hRc.inter hSc using 1
  ext z
  simp [feasiblePairs,weak,red,blue,and_assoc,and_left_comm,and_comm]

theorem feasible_min (hc : ProfileCompactInput) (hne : ∃ r, feasible r) :
    ∃ ρ, feasible ρ ∧ ∀ r, feasible r → ρ ≤ r := by
  obtain ⟨r,hr⟩ := hne
  obtain ⟨z,hz,_⟩ := (mem_feasiblePairs_iff r).1 hr
  obtain ⟨m,hm,hmin⟩ := (feasiblePairs_compact hc).exists_isMinOn ⟨z,hz⟩ continuous_snd.continuousOn
  refine ⟨m.2,(mem_feasiblePairs_iff m.2).2 ⟨m,hm,rfl⟩,fun w hw => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (mem_feasiblePairs_iff w).1 hw
  exact hmin hx

theorem feasible_bracket (raz : RazborovInput) {r : ℝ} (h : feasible r) : 1964/1000 < r := by
  obtain ⟨hr,W,hx,hw⟩ := h
  exact final_lower_bracket_no_input ⟨by linarith [hx.1],hx.2⟩ hr.1 (goodman W)
     (raz W ⟨by linarith [hx.1],hx.2⟩) hw

theorem strict_rate_down (W : Graphon) {r : ℝ} (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3))
    (hr : r ∈ Ioc 0 R) (h : strict (profile W).x (A (profile W)) (B (profile W)) r) :
    ∃ r', r' < r ∧ feasible r' := by
  have hp := P_pos (show (profile W).x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hq := Q_pos (show (profile W).x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have ha : Continuous (fun v : ℝ => red (profile W).x (A (profile W)) v) := continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hp.ne')
  have hb : Continuous (fun v : ℝ => blue (profile W).x (B (profile W)) v) := continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hq.ne')
  have hn : ∀ᶠ v : ℝ in 𝓝 r, 0 < v ∧ strict (profile W).x (A (profile W)) (B (profile W)) v := by
    filter_upwards [continuousAt_const.eventually_lt continuous_id.continuousAt hr.1,
      ha.continuousAt.eventually_lt continuousAt_const h.1,
      hb.continuousAt.eventually_lt continuousAt_const h.2] with v h0 h1 h2
    exact ⟨h0,h1,h2⟩
  have hnl : ∀ᶠ v : ℝ in 𝓝[<] r, 0 < v ∧ strict (profile W).x (A (profile W)) (B (profile W)) v ∧ v < r := by
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv hvr
    exact ⟨hv.1,hv.2,hvr⟩
  obtain ⟨v,hv,hs,hle⟩ := hnl.exists
  exact ⟨v,hle,⟨⟨hv.le,hle.le.trans hr.2⟩,W,hx,hs.1.le,hs.2.le⟩⟩

theorem rate_down_with_blue_strict (W : Graphon) {r : ℝ}
    (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3)) (hr : r ∈ Ioc 0 R)
    (hR : red (profile W).x (A (profile W)) r ≤ 1)
    (hB : blue (profile W).x (B (profile W)) r < 1) :
    ∃ r', r' < r ∧ feasible r' := by
  let x := (profile W).x
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs : 0 < S x := S_pos (by linarith [hx.1])
  have hq := Q_pos hx'
  have hb : Continuous (fun v : ℝ => blue x (B (profile W)) v) :=
    continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hq.ne')
  have hn : ∀ᶠ v : ℝ in 𝓝[<] r, 0 < v ∧ blue x (B (profile W)) v < 1 ∧ v < r := by
    filter_upwards [(continuousAt_const.eventually_lt continuous_id.continuousAt hr.1).filter_mono nhdsWithin_le_nhds,
      (hb.continuousAt.eventually_lt continuousAt_const hB).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v h0 h1 h2
    exact ⟨h0,h1,h2⟩
  obtain ⟨v,h0,hb',hvr⟩ := hn.exists
  refine ⟨v,hvr,⟨⟨h0.le,hvr.le.trans hr.2⟩,W,hx, ?_,hb'.le⟩⟩
  rw [show v = r+(v-r) by ring, red_shift hx']
  exact (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le).trans (by
    rw [one_mul]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvr.le) hs.le))

theorem minimizers_tight (raz : RazborovInput) {r : ℝ} (hrF : feasible r)
    (hmin : ∀ y, feasible y → r ≤ y)
    (W : Graphon) (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3))
    (hc : weak (profile W).x (A (profile W)) (B (profile W)) r) :
    red (profile W).x (A (profile W)) r = 1 ∧ blue (profile W).x (B (profile W)) r = 1 := by
  have hr0 : 0 < r := by linarith [feasible_bracket raz hrF]
  have hrir : r ∈ Ioc 0 R := ⟨hr0,hrF.1.2⟩
  have hmid := feasible_middle hrF.1 W hx hc
  have heB : blue (profile W).x (B (profile W)) r = 1 := by
    by_contra hn
    obtain ⟨y,hy,hf⟩ := rate_down_with_blue_strict W hx hrir hc.1 (lt_of_le_of_ne hc.2 hn)
    exact hy.not_ge (hmin y hf)
  refine ⟨?_,heB⟩
  by_contra hn
  have hrS := lt_of_le_of_ne hc.1 hn
  let Z := profile (complement W)
  let Y (v : ℝ) : Profile := ⟨-(scaleX Z v),scaleB Z v,scaleA Z v⟩
  have hY0 : Y 0 = profile W := by
    change (⟨-(scale Z 0).x,(scale Z 0).b,(scale Z 0).a⟩ : Profile) = _
    rw [scale_zero]
    simp [Z,profile_complement]
  have hYP : P (Y 0).x ≠ 0 := by rw [hY0]; exact (P_pos ⟨by linarith [hx.1],by linarith [hx.2]⟩).ne'
  have hX : Continuous (fun v => (Y v).x) := by unfold Y scaleX; dsimp; fun_prop
  have hAA : Continuous (fun v => A (Y v)) := by unfold Y A scaleB; dsimp; fun_prop
  have hPR : Continuous (fun v => P (Y v).x) := by unfold P; fun_prop
  have hRL : ContinuousAt (fun v => red (Y v).x (A (Y v)) r) 0 :=
      hAA.continuousAt.mul (hPR.continuousAt.rpow_const (Or.inl hYP))
  have hN : ∀ᶠ v : ℝ in 𝓝 0, (Y v).x ∈ Ioo (1/10:ℝ) (1/3) ∧
      red (Y v).x (A (Y v)) r < 1 ∧ v < 1 := by
    filter_upwards [hX.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hY0 ▸ hmid)),
      hRL.eventually_lt continuousAt_const (by rw [hY0]; exact hrS),
      continuous_id.continuousAt.eventually_lt continuousAt_const (zero_lt_one : (0:ℝ)<1)]
      with v h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have hN' : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), 0 < v ∧
      (Y v).x ∈ Ioo (1/10:ℝ) (1/3) ∧ red (Y v).x (A (Y v)) r < 1 ∧ v < 1 := by
    filter_upwards [self_mem_nhdsWithin,hN.filter_mono nhdsWithin_le_nhds] with v hv hv'
    exact ⟨hv,hv'⟩
  obtain ⟨v,hv,hXv,hRedV,hv1⟩ := hN'.exists
  let W' := complement (rescale (complement W) v ⟨hv.le,hv1.le⟩)
  have hWP : profile W' = Y v := by
    unfold W'
    rw [profile_complement]
    exact congrArg (fun X : Profile => (⟨-X.x,X.b,X.a⟩ : Profile))
      (@profile_rescale (complement W) v ⟨hv.le,hv1.le⟩)
  have hQ : 0 < Q (profile W).x := Q_pos ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hBlueV : blue (Y v).x (B (Y v)) r < 1 := by
    have hQv : Q (Y v).x = (1-v)*Q (profile W).x := by
      simp [Y, scaleX, Z, profile_complement,Q,sub_eq_add_neg]
    have hBv : B (Y v) = (1-v)^3 * B (profile W) := by
      simp [B,Y,scaleA,Z,profile_complement]
      ring
    rw [blue,hQv,hBv,Real.mul_rpow (sub_nonneg.mpr hv1.le) hQ.le,
      mul_mul_mul_comm, ← blue, heB, mul_one]
    exact (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hv1.le) _)
      (Real.rpow_le_one (sub_nonneg.mpr hv1.le) (by linarith) hr0.le)).trans_lt
      (pow_lt_one₀ (sub_nonneg.mpr hv1.le) (by linarith) (by decide))
  obtain ⟨y,hy,hf⟩ := strict_rate_down W' ⟨by rw [hWP]; exact hXv.1.le,by rw [hWP]; exact hXv.2.le⟩ hrir
    (by rw [hWP]; exact ⟨hRedV,hBlueV⟩)
  exact hy.not_ge (hmin y hf)

#print axioms minimizers_tight
#print axioms feasible_min
#print axioms strict_rate_down
end
end OSP.LeeNoel
