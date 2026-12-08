import LeeNoelEffectiveSample
import LeeNoelEffectiveComplete
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology
private theorem upper_grid_strict {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < R) (W : Graphon)
    (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3))
    (hR : red (profile W).x (A (profile W)) ρ = 1)
    (hB : blue (profile W).x (B (profile W)) ρ = 1) :
    ∃ C > 0, ∀ᶠ (k : ℕ) in atTop, ∃ l : ℕ,
      (l:ℝ)/(k:ℝ) ≤ ρ+C/(k:ℝ) ∧ (l:ℝ)/(k:ℝ) ≤ R ∧
      ∃ W' : Graphon, (profile W').x ∈ Ioo (1/10:ℝ) (1/3) ∧
        strict (profile W').x (A (profile W')) (B (profile W')) (l/(k:ℝ)) := by
  obtain ⟨Ct,hCt,e0,he,b,hb,hd⟩ := uniform_descent_tube
  let C := 100*Ct+1
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min (b/100) (min (ρ/C) ((R-ρ)/C))
  have hε : 0 < ε := lt_min (div_pos hb (by norm_num)) (lt_min (div_pos hρ.1 hC)
    (div_pos (sub_pos.mpr hρ.2) hC))
  refine ⟨C,hC,?_⟩
  filter_upwards [one_div_small hε,eventually_ge_atTop 200] with k hk hk200
  let δ := 1/(k:ℝ)
  have hδ : 0 < δ := by exact div_pos zero_lt_one hk.1
  have hk0 : 0 < k := by exact_mod_cast hk.1
  have hbδ : δ ≤ b/100 := hk.2.trans (min_le_left _ _)
  have hρδ : C*δ ≤ ρ := by
    have hh := hk.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 hh
  have hRδ : C*δ ≤ R-ρ := by
    have hh := hk.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 hh
  let z := mkState W ρ
  let v := 100*δ
  have hv : v ∈ Icc 0 b := ⟨by dsimp [v]; positivity,by dsimp [v]; linarith⟩
  have hz := mkState_mem W ⟨hρ.1.le,hρ.2.le⟩ hx
  have hres : residual z < e0 := by
    change (red (profile W).x (A (profile W)) ρ-1)^2+
      (blue (profile W).x (B (profile W)) ρ-1)^2 < e0
    simpa [hR,hB] using he
  have hh := hd z hz hres v hv
  have hv1 : v < 1 := hh.1.2.2.1
  let W' := rescale W v ⟨hv.1,hv1.le⟩
  let t := ρ+stateTilt z*v
  have hWP : profile W' = scale (profile W) v := profile_rescale W _
  have hxx : (profile W').x ∈ Ioo (0:ℝ) 1 := by
    rw [hWP]
    exact ⟨hh.1.2.2.2.1,hh.1.2.2.2.2.1⟩
  have hxx' : (profile W').x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hxx.1],hxx.2⟩
  have hxx0 : (profile W).x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ha : 0 < (profile W).a := hh.1.1.2.2.1
  have ha' : 0 < (profile W').a := by rw [hWP]; exact mul_pos (pow_pos (sub_pos.mpr hv1) _) ha
  have hb' : 0 < (profile W').b := by rw [hWP]; exact hh.1.2.2.2.2.2.1
  have hb0 : 0 < (profile W).b := hh.1.1.2.2.2
  have hR0 : redLog (profile W) ρ = 0 := Real.exp_injective (by rw [← red_exp_log hxx0 ha,hR, Real.exp_zero])
  have hB0 : blueLog (profile W) ρ = 0 := Real.exp_injective (by rw [← blue_exp_log hxx0 hb0,hB, Real.exp_zero])
  have hRt : redLog (profile W') t ≤ -2*δ := by
    rw [hWP]
    have hh' : redLog (scale (profile W) v) t ≤ redLog (profile W) ρ-v/50 := hh.2.2.1
    linarith only [hh',hR0,show v=100*δ from rfl]
  have hBt : blueLog (profile W') t ≤ -2*δ := by
    rw [hWP]
    have hh' : blueLog (scale (profile W) v) t ≤ blueLog (profile W) ρ-v/50 := hh.2.2.2
    linarith only [hh',hB0,show v=100*δ from rfl]
  have htabs : |t-ρ| ≤ 100*Ct*δ := by
    rw [show t-ρ=stateTilt z*v by unfold t; ring, abs_mul,abs_of_nonneg hv.1]
    calc
      _ ≤ Ct*v := mul_le_mul_of_nonneg_right hh.2.1.le hv.1
      _ = _ := by dsimp [v]; ring
  have ht0 : 0 ≤ t := by
    have h := (abs_le.mp htabs).1
    dsimp [C] at hρδ
    nlinarith only [h,hρδ,hδ]
  let l := ⌈(k:ℝ)*t⌉₊
  let r := (l:ℝ)/(k:ℝ)
  have hgrid : t ≤ r ∧ r < t+δ := ceil_grid hk.1 ht0
  have hrB : r ≤ ρ+C*δ := by
    dsimp [C]
    nlinarith only [(abs_le.mp htabs).2,hgrid.2]
  have hrR : r ≤ R := by linarith
  have hs : S (profile W').x ∈ Icc 0 1 := by
    refine ⟨(S_pos hxx.1).le,?_⟩
    unfold S
    have h := Real.log_le_sub_one_of_pos (P_pos hxx')
    rw [show P (profile W').x-1 = (profile W').x by unfold P; ring] at h
    exact h.trans hxx.2.le
  have hu : 0 < U (profile W').x := U_pos hxx
  have hrLog : redLog (profile W') r < 0 := by
    have he : redLog (profile W') r = redLog (profile W') t+(r-t)*S (profile W').x := by unfold redLog; ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hgrid.1)
    nlinarith only [hRt,hh,hgrid.2,hδ]
  have hbLog : blueLog (profile W') r < 0 := by
    have he : blueLog (profile W') r = blueLog (profile W') t-(r-t)*U (profile W').x := by unfold blueLog; ring
    rw [he]
    linarith only [hBt,mul_nonneg (sub_nonneg.mpr hgrid.1) hu.le,hδ]
  refine ⟨l,?_,hrR,W',?_⟩
  · exact hrB.trans_eq (by dsimp [δ]; ring)
  · have hstrict := strict_from_logs hxx' ha' hb' hrLog hbLog
    have hw : witnesses k (profile W').x (A (profile W')) (B (profile W')) (l/(k:ℝ)) := by
      apply witnesses_of_strict hk0 _ _ hstrict
      · rw [red_exp_log hxx' ha']; exact (Real.exp_pos _).le
      · rw [blue_exp_log hxx' hb']; exact (Real.exp_pos _).le
    exact ⟨normalized_middle hk200 ⟨by positivity,hrR⟩ W' hxx.1.le hw,hstrict⟩


#print axioms upper_grid_strict

def sampleSize (s : ℕ) : ℕ := 13825*(s+20)^2

theorem meshError_bounds (s : ℕ) : 0 < meshError s ∧ meshError s ≤ (1:ℝ)/20 := by
  unfold meshError
  have hN : (20:ℝ) ≤ (s+20:ℕ) := by exact_mod_cast (Nat.le_add_left 20 s)
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hN⟩

theorem mesh_net (mom : SampleMomentsInput) (s : ℕ) (W : Graphon) :
    ∃ G : FiniteProfileGraph (sampleSize s+1), closeBy (meshError s) W (ofFinite (sampleSize s) G) := by
  have hN : (20:ℝ) ≤ (s+20:ℕ) := by exact_mod_cast (Nat.le_add_left 20 s)
  have hN0 : (0:ℝ)<(s+20:ℕ) := by linarith
  apply sample_net mom (sampleSize s) (meshError_bounds s).1
  · unfold meshError sampleSize
    push_cast
    have hN1 : (0:ℝ)<(s:ℝ)+20 := by positivity
    have hN2 : (0:ℝ)<13825*((s:ℝ)+20)^2+1 := by positivity
    rw [div_pow,one_div_pow]
    apply (div_lt_iff₀ hN2).2
    field_simp
    nlinarith only [sq_nonneg ((s:ℝ)+20)]
  · unfold meshError sampleSize
    push_cast
    have hN1 : (0:ℝ)<(s:ℝ)+20 := by positivity
    have hN2 : (0:ℝ)<13825*((s:ℝ)+20)^2+1 := by positivity
    apply (div_le_iff₀ hN2).2
    field_simp
    nlinarith only [sq_nonneg (s:ℝ),Nat.cast_nonneg (α := ℝ) s]

theorem certified_lower (mom : SampleMomentsInput) {L : ℝ} (hL : 0 ≤ L) {s : ℕ}
    (h : lowerCertificate L (meshError s) (sampleSize s) s) :
    ∀ r ∈ Icc (0:ℝ) L, ¬ feasible r :=
  lowerCertificate_sound ⟨(meshError_bounds s).1.le,(meshError_bounds s).2⟩ hL (mesh_net mom s) h

def upperCertificate (r : ℝ) (m : ℕ) (G : FiniteProfileGraph (m+1)) : Prop :=
  r ∈ Icc 0 R ∧ (profile (ofFinite m G)).x ∈ Icc (1/10:ℝ) (1/3) ∧
  strict (profile (ofFinite m G)).x (A (profile (ofFinite m G))) (B (profile (ofFinite m G))) r

theorem upperCertificate_feasible {r : ℝ} {m : ℕ} {G : FiniteProfileGraph (m+1)} (h : upperCertificate r m G) :
    feasible r := ⟨h.1,ofFinite m G,h.2.1,h.2.2.1.le,h.2.2.2.le⟩

theorem upper_sample (mom : SampleMomentsInput) (r : ℝ) (hr : r ∈ Icc 0 R)
    (W : Graphon) (hx : (profile W).x ∈ Ioo (1/10:ℝ) (1/3))
    (hs : strict (profile W).x (A (profile W)) (B (profile W)) r) :
    ∃ (s : ℕ) (G : FiniteProfileGraph (sampleSize s+1)), upperCertificate r (sampleSize s) G := by
  let z := tripleProfile W
  let f := fun t : ℝ × ℝ × ℝ => red t.1 (8*t.2.1) r
  let g := fun t : ℝ × ℝ × ℝ => blue t.1 (8*t.2.2) r
  have hP : P z.1 ≠ 0 := by
    change P (profile W).x ≠ 0
    unfold P
    exact ne_of_gt (by linarith [hx.1])
  have hQ : Q z.1 ≠ 0 := by
    change Q (profile W).x ≠ 0
    unfold Q
    exact ne_of_gt (by linarith [hx.2])
  have hfc : ContinuousAt f z :=
    ((continuous_const.mul (continuous_fst.comp continuous_snd)).continuousAt).mul
      (((continuous_const.add continuous_fst).continuousAt).rpow_const (Or.inl hP))
  have hgc : ContinuousAt g z :=
    ((continuous_const.mul (continuous_snd.comp continuous_snd)).continuousAt).mul
      (((continuous_const.sub continuous_fst).continuousAt).rpow_const (Or.inl hQ))
  have hxc : Tendsto (fun t : ℝ × ℝ × ℝ => t.1) (𝓝 z) (𝓝 z.1) := continuous_fst.tendsto z
  have hxev : ∀ᶠ t in 𝓝 z, t.1 ∈ Ioo (1/10:ℝ) (1/3) :=
    hxc.eventually (Ioo_mem_nhds hx.1 hx.2)
  have hev : ∀ᶠ t in 𝓝 z, t.1 ∈ Ioo (1/10:ℝ) (1/3) ∧ f t < 1 ∧ g t < 1 :=
    hxev.and ((hfc.eventually_lt continuousAt_const hs.1).and (hgc.eventually_lt continuousAt_const hs.2))
  obtain ⟨η,hη,hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsmall : ∀ᶠ s : ℕ in atTop, meshError s < η :=
    meshError_zero.eventually_lt tendsto_const_nhds hη
  obtain ⟨s,hs0⟩ := Filter.Eventually.exists hsmall
  obtain ⟨G,hG⟩ := mesh_net mom s W
  let V := ofFinite (sampleSize s) G
  have ha : |(profile V).a-(profile W).a| ≤ meshError s := by
    have ha' := hG.2.1
    unfold A at ha'
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8),abs_sub_comm] at ha'
    linarith only [ha',abs_nonneg ((profile V).a-(profile W).a)]
  have hb : |(profile V).b-(profile W).b| ≤ meshError s := by
    have hb' := hG.2.2
    unfold B at hb'
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8),abs_sub_comm] at hb'
    linarith only [hb',abs_nonneg ((profile V).b-(profile W).b)]
  have hdist : dist (tripleProfile V) z ≤ meshError s := by
    unfold z tripleProfile
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (by rw [abs_sub_comm]; exact hG.1) (max_le ha hb)
  obtain ⟨hx',hfr,hgr⟩ := hball (hdist.trans_lt hs0)
  exact ⟨s,G,hr,⟨hx'.1.le,hx'.2.le⟩,hfr,hgr⟩

#print axioms certified_lower
#print axioms upper_sample


theorem effective_brackets (mom : SampleMomentsInput) (hc : ProfileCompactInput) (raz : RazborovInput)
    {ρ : ℝ} (hρ : feasible ρ) (hmin : ∀ r, feasible r → ρ ≤ r) (hR : ρ < R) :
    ∀ η > (0:ℝ),
      ∃ (p q : ℚ) (s t : ℕ) (G : FiniteProfileGraph (sampleSize t+1)),
      0 ≤ p ∧ (p:ℝ) < ρ ∧ ρ < (q:ℝ) ∧ (q:ℝ)-(p:ℝ) < η ∧
      lowerCertificate (p:ℝ) (meshError s) (sampleSize s) s ∧ upperCertificate (q:ℝ) (sampleSize t) G := by
  intro η hη
  have hρ' := hρ
  obtain ⟨_,W,hx,hw⟩ := hρ'
  obtain ⟨hRed,hBlue⟩ := minimizers_tight raz hρ hmin W hx hw
  have hρ0 : 0 < ρ := by linarith [feasible_bracket raz hρ]
  obtain ⟨p,hp1,hp2⟩ := exists_rat_btwn (max_lt hρ0 (show ρ-η/2<ρ by linarith))
  have hp0 : (0:ℝ) ≤ p := ((le_max_left _ _).trans hp1.le)
  obtain ⟨s,hs⟩ := lowerCertificate_complete hc ⟨hp0,hp2.le.trans hR.le⟩ (fun r hr hf =>
    (not_lt_of_ge (hmin r hf)) (hr.2.trans_lt hp2))
  obtain ⟨C,hC,hu⟩ := upper_grid_strict ⟨hρ0,hR⟩ W hx hRed hBlue
  have hγ : ∀ᶠ k : ℕ in atTop, C/(k:ℝ) < η/2 :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt tendsto_const_nhds (by positivity)
  obtain ⟨k,hk,hclose,hk0⟩ := (hu.and (hγ.and (eventually_ge_atTop 1))).exists
  obtain ⟨l,hlt,hle,V,hVx,hVs⟩ := hk
  let q : ℚ := (l:ℚ)/(k:ℚ)
  have hq : (q:ℝ) = (l:ℝ)/(k:ℝ) := by dsimp [q]; push_cast; rfl
  have hqR : (q:ℝ) ∈ Icc 0 R := by rw [hq]; exact ⟨by positivity,hle⟩
  have hVs' : strict (profile V).x (A (profile V)) (B (profile V)) (q:ℝ) := hq.symm ▸ hVs
  obtain ⟨t,G,hcert⟩ := upper_sample mom (q:ℝ) hqR V hVx hVs'
  have hqStrict : ρ < (q:ℝ) := by
    apply lt_of_le_of_ne (hmin _ (upperCertificate_feasible hcert))
    intro heq
    have hWeak : weak (profile V).x (A (profile V)) (B (profile V)) ρ := by
      rw [heq]
      exact ⟨hVs'.1.le,hVs'.2.le⟩
    have hT := (minimizers_tight raz hρ hmin V ⟨hVx.1.le,hVx.2.le⟩ hWeak).1
    rw [heq] at hT
    exact hVs'.1.ne hT
  exact ⟨p,q,s,t,G,by exact_mod_cast hp0,hp2,hqStrict,by linarith [hq,hlt,hclose,lt_of_le_of_lt (le_max_right 0 (ρ-η/2)) hp1],hs _,hcert⟩

#print axioms effective_brackets

end
end OSP.LeeNoel
