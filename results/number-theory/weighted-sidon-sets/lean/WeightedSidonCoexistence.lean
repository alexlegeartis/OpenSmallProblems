import WeightedSidonFixedLimit
import WeightedSidonPhases
open Finset BigOperators Filter Topology
namespace OSP.WeightedSidon

lemma floorSize_ratio (ρ : ℝ) (hρ : 0≤ρ) :
    Tendsto (fun n : ℕ => (⌊ρ*Real.sqrt (n:ℝ)⌋₊:ℝ)/Real.sqrt n) atTop (𝓝 ρ) := by
  have hSmall : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sqrt_nat_tendsto_top
  have hLow := (tendsto_const_nhds (x:=ρ)).sub hSmall
  rw [sub_zero] at hLow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    apply (le_div_iff₀ hs).mpr
    have ht := Nat.lt_floor_add_one (ρ*Real.sqrt (n:ℝ))
    have hh : (ρ-(Real.sqrt (n:ℝ))⁻¹)*Real.sqrt n=ρ*Real.sqrt n-1 := by
      rw [sub_mul,inv_mul_cancel₀ hs.ne']
    rw [hh]
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    exact (div_le_iff₀ hs).mpr (Nat.floor_le (mul_nonneg hρ hs.le))

theorem size_neighborhood_has_full_exponential_rate (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (eps eta : ℝ) (he : 0<eps) (ht : 0<eta) :
    ∃ N : ℕ, ∀ n≥N, Real.exp (-eta*Real.sqrt n) ≤
      weightedEvent n c (fun A => |(A.card:ℝ)/Real.sqrt n-typicalCoeff c a|<eps) := by
  let ρ := typicalCoeff c a
  have hρ : 0≤ρ := by unfold ρ typicalCoeff; positivity
  let k (n : ℕ) := ⌊ρ*Real.sqrt (n:ℝ)⌋₊
  have hk : Tendsto (fun n => (k n:ℝ)/Real.sqrt n) atTop (𝓝 ρ) := floorSize_ratio ρ hρ
  obtain ⟨N₁,h₁⟩ := fixed_size_event_lower_exp seed pnt Y hc hmax k hk eta ht
  obtain ⟨N₂,h₂⟩ := Metric.tendsto_atTop.mp hk eps he
  refine ⟨max N₁ N₂,?_⟩
  intro n hn
  have hh := (h₁ n ((le_max_left ..).trans hn)).2
  apply hh.trans (weighted_event_mono n hc _)
  intro A _ hA
  rw [hA]
  exact (show dist ((k n:ℝ)/Real.sqrt n) ρ<eps from h₂ n ((le_max_right ..).trans hn))

lemma full_band_count {n : ℕ} {A : Finset ℕ} (hA : A∈sidonFamily n) :
    countBand (band 1 n) A=A.card := by
  classical
  have hSub := mem_powerset.mp (mem_filter.mp hA).1
  unfold countBand
  rw [filter_true_of_mem]
  intro x hx
  exact if_pos (intSite_bounds (hSub hx))

lemma full_band_partition (n : ℕ) (c h : ℝ) :
    partition n (siteTilt c h 1 n)=partition n (fun _ => c*Real.exp h) := by
  classical
  unfold partition
  apply sum_congr rfl
  intro A hA
  have hSub := mem_powerset.mp (mem_filter.mp hA).1
  apply prod_congr rfl
  intro x hx
  unfold siteTilt
  rw [show band 1 n x=1 from if_pos (intSite_bounds (hSub hx)),mul_one]

lemma width_tilt_quadratic {a : ℕ} (ha : 0<a) {c h : ℝ} (hc : 0<c) (hh : |h|≤1) :
    widthScore a (c*Real.exp h)≤widthScore a c+h*typicalCoeff c a+h^2 := by
  classical
  let A := range a
  have hA : A.card=a := card_range _
  have hx (x : ℕ) (h : x∈A) : band 0 a x=1 := if_pos ⟨Int.natCast_nonneg _,by have hn := mem_range.mp h; omega⟩
  have hK : countBand (band 0 a) A=a := by
    unfold countBand
    rw [filter_true_of_mem hx,hA]
  have hF : (∑ x∈A,siteTilt c h 0 a x)=(a:ℝ)*(c*Real.exp h) := by
    have h (x : ℕ) (hh : x∈A) : siteTilt c h 0 a x=c*Real.exp h := by simp [siteTilt,hx x hh]
    rw [sum_congr (rfl : A=A) h,sum_const,nsmul_eq_mul,hA]
  have hLog := tilt_matching_width_log (P:=A) hc hh 0 a
  rw [hF,hA,hK] at hLog
  let v := Real.sqrt (a:ℝ)
  have hv : 0<v := Real.sqrt_pos.2 (by exact_mod_cast ha)
  have hv2 : v^2=a := Real.sq_sqrt (Nat.cast_nonneg _)
  have hV : 1≤v := by
    have ha' : (1:ℝ)≤a := by exact_mod_cast ha
    simpa [v] using Real.sqrt_le_sqrt ha'
  unfold widthScore
  change Real.log (1+(a:ℝ)*(c*Real.exp h))/v ≤
    Real.log (1+(a:ℝ)*c)/v + h*typicalCoeff c a + h^2
  apply (div_le_iff₀ hv).mpr
  have he : (h*typicalCoeff c a)*v = (c*(a:ℝ)/(1+(a:ℝ)*c))*h := by
    unfold typicalCoeff
    change h*(c*v/(1+(a:ℝ)*c))*v=_
    field_simp
    rw [hv2]
  have hz := mul_le_mul_of_nonneg_left hV (sq_nonneg h)
  have hInv : Real.log (1+(a:ℝ)*c)/v*v=Real.log (1+(a:ℝ)*c) := div_mul_cancel₀ _ hv.ne'
  nlinarith only [hLog,he,hz,hInv]

lemma phase_local_radius {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a) :
    let c := transposePoint hz hgz a ha
    ∃ e : ℝ, 0<e ∧ ∀ h : ℝ, |h|<e → c*Real.exp h∈Set.Ioo (z/(a+1:ℕ)) (z/a) := by
  dsimp only
  let c := transposePoint hz hgz a ha
  have hh := (transposePoint_spec hz hgz a ha).1
  have hCont : Continuous (fun h : ℝ => c*Real.exp h) := continuous_const.mul Real.continuous_exp
  have h0 : c*Real.exp 0∈Set.Ioo (z/(a+1:ℕ)) (z/a) := by simpa only [Real.exp_zero,mul_one] using hh
  have h : ∀ᶠ y in 𝓝 0, c*Real.exp y∈Set.Ioo (z/(a+1:ℕ)) (z/a) :=
    (isOpen_Ioo.preimage hCont).mem_nhds h0
  obtain ⟨e,he,heP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨e,he,?_⟩
  intro t ht
  apply heP
  simpa only [Real.dist_eq,sub_zero] using ht

#print axioms size_neighborhood_has_full_exponential_rate

def BadCoexistence (n : ℕ) (L U eps : ℝ) (A : Finset ℕ) : Prop :=
  (A.card:ℝ)/Real.sqrt n<L-eps ∨ U+eps<(A.card:ℝ)/Real.sqrt n

theorem phase_outer_tail (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {z : ℝ} (hz : 0<z) (hgz : phaseG z=0)
    (a : ℕ) (ha : 0<a) (eps : ℝ) (he : 0<eps) :
    let c := transposePoint hz hgz a ha
    ∃ d : ℝ, 0<d ∧ ∃ N : ℕ, ∀ n≥N,
      weightedEvent n c (BadCoexistence n (typicalCoeff c (a+1)) (typicalCoeff c a) eps)≤
        Real.exp (-d*Real.sqrt n) := by
  dsimp only
  let c := transposePoint hz hgz a ha
  let C := widthScore a c
  let L := typicalCoeff c (a+1)
  let U := typicalCoeff c a
  have hSpec := transposePoint_spec hz hgz a ha
  have hc : 0<c := (div_pos hz (by positivity)).trans hSpec.1.1
  have hCA : WidthWinner c a := (transposePoint_winners hz hgz a ha a).mpr (Or.inl rfl)
  have hm : WidthMaximum c C a := ⟨ha,rfl,hCA.2⟩
  have hCA' : WidthWinner c (a+1) := (transposePoint_winners hz hgz a ha _).mpr (Or.inr rfl)
  have hCC : widthScore (a+1) c=C := by
    have hh : adjacentDiff a c=0 := hSpec.2
    unfold adjacentDiff at hh
    dsimp [C]
    linarith
  obtain ⟨r,hr,hR⟩ := phase_local_radius hz hgz a ha
  let t := min (r/2) (min 1 (eps/4))
  have ht : 0<t := lt_min (by linarith) (lt_min zero_lt_one (by linarith))
  have htr : t<r := (min_le_left ..).trans_lt (by linarith)
  have ht1 : t≤1 := (min_le_right ..).trans (min_le_left ..)
  have hte : t≤eps/4 := (min_le_right ..).trans (min_le_right ..)
  let cPos := c*Real.exp t
  let cNeg := c*Real.exp (-t)
  have hcPos : 0<cPos := mul_pos hc (Real.exp_pos _)
  have hcNeg : 0<cNeg := mul_pos hc (Real.exp_pos _)
  have hRight : c<cPos := by
    have h := Real.exp_lt_exp.mpr ht
    rw [Real.exp_zero] at h
    have hh := mul_lt_mul_of_pos_left h hc
    rwa [mul_one] at hh
  have hLeft : cNeg<c := by
    have h := Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    rw [Real.exp_zero] at h
    have hh := mul_lt_mul_of_pos_left h hc
    rwa [mul_one] at hh
  have hP := hR t (by rw [abs_of_pos ht]; exact htr)
  have hM := hR (-t) (by rw [abs_neg,abs_of_pos ht]; exact htr)
  have hRightW := ((transpose_local_direction hz hgz a ha cPos hP).2 hRight a).mpr rfl
  have hLeftW := ((transpose_local_direction hz hgz a ha cNeg hM).1 hLeft (a+1)).mpr rfl
  have hWp : WidthMaximum cPos (widthScore a cPos) a := ⟨ha,rfl,hRightW.2⟩
  have hWm : WidthMaximum cNeg (widthScore (a+1) cNeg) (a+1) := ⟨by omega,rfl,hLeftW.2⟩
  have hUp := width_tilt_quadratic ha hc (h:=t) (by rwa [abs_of_pos ht])
  have hUm := width_tilt_quadratic (a:=a+1) (by omega) hc (h:=-t) (by rwa [abs_neg,abs_of_pos ht])
  rw [hCC] at hUm
  let η := t*eps/8
  have hη : 0<η := by positivity
  obtain ⟨N₁,h₁⟩ := logPressure_converges_for_max seed pnt Y hc hm η hη
  obtain ⟨N₂,h₂⟩ := logPressure_converges_for_max seed pnt Y hcPos hWp η hη
  obtain ⟨N₃,h₃⟩ := logPressure_converges_for_max seed pnt Y hcNeg hWm η hη
  let d := t*eps/2
  have hd : 0<d := by positivity
  obtain ⟨N₄,h₄⟩ := polynomial_tail_absorption d hd
  refine ⟨d/2,by positivity,max 1 (max N₁ (max N₂ (max N₃ N₄))),?_⟩
  intro n hn
  have hn1 : 1≤n := (le_max_left ..).trans hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hn₁ : N₁≤n := by omega
  have hn₂ : N₂≤n := by omega
  have hn₃ : N₃≤n := by omega
  have hn₄ : N₄≤n := by omega
  have h0 := (abs_le.mp (h₁ n hn₁)).1
  have h0' : (C-η)*Real.sqrt n≤Real.log (partition n (fun _ => c)) :=
    (le_div_iff₀ hs).mp (by change _≤logPressure n c; linarith)
  have hUpperPos : Real.log (partition n (siteTilt c t 1 n)) ≤
      (C+t*U+t^2+η)*Real.sqrt n := by
    rw [full_band_partition]
    have h := (abs_le.mp (h₂ n hn₂)).2
    have h' : logPressure n cPos≤C+t*U+t^2+η := by dsimp [cPos,C,U] at *; linarith
    exact (div_le_iff₀ hs).mp h'
  have hUpperNeg : Real.log (partition n (siteTilt c (-t) 1 n)) ≤
      (C-t*L+t^2+η)*Real.sqrt n := by
    rw [full_band_partition]
    have h := (abs_le.mp (h₃ n hn₃)).2
    have h' : logPressure n cNeg≤C-t*L+t^2+η := by dsimp [cNeg,C,L] at *; nlinarith
    exact (div_le_iff₀ hs).mp h'
  have htRate : (t^2+2*η-t*eps)*Real.sqrt n≤-d*Real.sqrt n := by
    apply mul_le_mul_of_nonneg_right _ hs.le
    dsimp [η,d]
    nlinarith only [mul_le_mul_of_nonneg_left hte ht.le]
  let lower (A : Finset ℕ) : Prop := (A.card:ℝ)/Real.sqrt n<L-eps
  let upper (A : Finset ℕ) : Prop := U+eps<(A.card:ℝ)/Real.sqrt n
  have hU : weightedEvent n c upper≤Real.exp (-d*Real.sqrt n) := by
    apply (weighted_event_markov (h:=t) (z:=t*((U+eps)*Real.sqrt n)) hc 1 n upper _).trans
    · apply Real.exp_le_exp.mpr
      nlinarith only [hUpperPos,h0',htRate]
    · intro A hA hB
      rw [full_band_count hA]
      exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hs).mp hB).le ht.le
  have hL : weightedEvent n c lower≤Real.exp (-d*Real.sqrt n) := by
    apply (weighted_event_markov (h:=-t) (z:=(-t)*((L-eps)*Real.sqrt n)) hc 1 n lower _).trans
    · apply Real.exp_le_exp.mpr
      nlinarith only [hUpperNeg,h0',htRate]
    · intro A hA hB
      rw [full_band_count hA]
      exact mul_le_mul_of_nonpos_left ((div_lt_iff₀ hs).mp hB).le (neg_nonpos.mpr ht.le)
  let P (flag : Bool) (A : Finset ℕ) := if flag then lower A else upper A
  have hInc : weightedEvent n c (BadCoexistence n L U eps)≤
      weightedEvent n c (fun A => ∃ i∈(univ : Finset Bool), P i A) := by
    apply weighted_event_mono n hc
    intro A _ h
    rcases h with h | h
    · exact ⟨true,mem_univ _,h⟩
    · exact ⟨false,mem_univ _,h⟩
  refine hInc.trans ((weighted_event_union_bound hc univ P).trans ?_)
  have hR : (∑ i : Bool, weightedEvent n c (P i))≤2*Real.exp (-d*Real.sqrt n) := by
    have hh := sum_le_sum (s:=(univ : Finset Bool)) (fun i _ =>
      show weightedEvent n c (P i)≤Real.exp (-d*Real.sqrt n) by cases i; exact hU; exact hL)
    simpa using hh
  refine hR.trans ((mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans (h₄ n hn₄))
  have h : (1:ℝ)≤n := by exact_mod_cast hn1
  nlinarith [mul_nonneg (show (n:ℝ)-1≥0 by linarith) (show (n:ℝ)+1≥0 by positivity)]

#print axioms phase_outer_tail

/-- Yang, Hypergraph containers with deferred constraints (2026), Eq. (4.8)
and its strict equality characterization. -/
def YangUnitWidthInput : Prop :=
  ∀ a : ℕ, 0<a → a≠4 → widthScore a 1<widthScore 4 1

theorem unweighted_sidon_spatial_profile (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangSpatialInput) (hYang : YangUnitWidthInput) :
    WidthWinner 1 4 ∧ (∀ a, WidthWinner 1 a → a=4) ∧
      typicalCoeff 1 4=2/5 ∧
      ∀ eps : ℝ, 0<eps → ∃ d : ℝ, 0<d ∧ ∃ N : ℕ, ∀ n≥N,
        weightedEvent n 1 (BadInterval n (2/5) eps)≤Real.exp (-d*Real.sqrt n) := by
  have hW : WidthWinner 1 4 := by
    refine ⟨by norm_num,?_⟩
    intro a ha
    by_cases h : a=4
    · rw [h]
    · exact (hYang a ha h).le
  have hT : typicalCoeff 1 4=2/5 := by
    unfold typicalCoeff
    have h4 : Real.sqrt (4:ℝ)=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [h4]
  refine ⟨hW,?_,hT,?_⟩
  · intro a ha
    by_contra! hh
    exact (hYang a ha.1 hh).not_ge (ha.2 4 (by norm_num))
  · rw [←hT]
    exact weighted_sidon_spatial_profile seed pnt Y zero_lt_one
      ⟨hW.1,rfl,hW.2⟩ hYang

theorem weighted_sidon_coexistence (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {z : ℝ} (hz : 0<z) (hgz : phaseG z=0)
    (a : ℕ) (ha : 0<a) (eps eta : ℝ) (he : 0<eps) (ht : 0<eta) :
    let c := transposePoint hz hgz a ha
    let L := typicalCoeff c (a+1)
    let U := typicalCoeff c a
    L<U ∧ ∃ d : ℝ, 0<d ∧ ∃ N : ℕ, ∀ n≥N,
      Real.exp (-eta*Real.sqrt n) ≤
        weightedEvent n c (fun A => |(A.card:ℝ)/Real.sqrt n-L|<eps) ∧
      Real.exp (-eta*Real.sqrt n) ≤
        weightedEvent n c (fun A => |(A.card:ℝ)/Real.sqrt n-U|<eps) ∧
      weightedEvent n c (BadCoexistence n L U eps)≤Real.exp (-d*Real.sqrt n) := by
  dsimp only
  let c := transposePoint hz hgz a ha
  have hc : 0<c := (div_pos hz (by positivity)).trans (transposePoint_spec hz hgz a ha).1.1
  have hwP := (transposePoint_winners hz hgz a ha a).mpr (Or.inl rfl)
  have hwM := (transposePoint_winners hz hgz a ha (a+1)).mpr (Or.inr rfl)
  have hM : WidthMaximum c (widthScore (a+1) c) (a+1) := ⟨hwM.1,rfl,hwM.2⟩
  have hP : WidthMaximum c (widthScore a c) a := ⟨hwP.1,rfl,hwP.2⟩
  obtain ⟨N₁,h₁⟩ := size_neighborhood_has_full_exponential_rate seed pnt Y hc hM eps eta he ht
  obtain ⟨N₂,h₂⟩ := size_neighborhood_has_full_exponential_rate seed pnt Y hc hP eps eta he ht
  obtain ⟨d,hd,N₃,h₃⟩ := phase_outer_tail seed pnt Y hz hgz a ha eps he
  exact ⟨(transition_slopes_strict_jump hz hgz ha).2.2,d,hd,max N₁ (max N₂ N₃),
    fun n hn => ⟨h₁ n (by omega),h₂ n (by omega),h₃ n (by omega)⟩⟩

#print axioms weighted_sidon_coexistence
#print axioms unweighted_sidon_spatial_profile

noncomputable def pressureConstant (c : ℝ) : ℝ :=
  if hc : 0<c then widthScore (Classical.choose (width_maximum_exists c hc)) c else 0

lemma pressureConstant_eq_winner {c : ℝ} (hc : 0<c) {a : ℕ} (h : WidthWinner c a) :
    pressureConstant c=widthScore a c := by
  rw [pressureConstant,dif_pos hc]
  let b := Classical.choose (width_maximum_exists c hc)
  obtain ⟨C,hC⟩ := Classical.choose_spec (width_maximum_exists c hc)
  have h1 := h.2 b hC.1
  have h2 := hC.2.2 a h.1
  rw [hC.2.1] at h2
  exact le_antisymm h1 h2

theorem weighted_sidon_pressure (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) (l H : ℝ) (hl : 0<l) (hH : l≤H) :
    ∀ eps : ℝ, 0<eps → ∃ N : ℕ, ∀ n≥N, ∀ c∈Set.Icc l H,
      |logPressure n c-pressureConstant c|≤eps := by
  intro eps he
  obtain ⟨N,hN⟩ := logPressure_uniform_on_compact seed pnt Y l H hl hH eps he
  refine ⟨N,?_⟩
  intro n hn c hc
  have hc0 := hl.trans_le hc.1
  obtain ⟨a,C,hC⟩ := width_maximum_exists c hc0
  have hW : WidthWinner c a := ⟨hC.1,by simpa only [hC.2.1] using hC.2.2⟩
  rw [pressureConstant_eq_winner hc0 hW,←hC.2.1]
  exact hN n hn c hc a C hC

theorem actual_pressure_corner {z : ℝ} (hz : 0<z) (hgz : phaseG z=0) (a : ℕ) (ha : 0<a) :
    let c := transposePoint hz hgz a ha
    HasDerivWithinAt (fun h : ℝ => pressureConstant (c*Real.exp h))
      (typicalCoeff c (a+1)) (Set.Iic 0) 0 ∧
    HasDerivWithinAt (fun h : ℝ => pressureConstant (c*Real.exp h))
      (typicalCoeff c a) (Set.Ici 0) 0 ∧
    typicalCoeff c (a+1)<typicalCoeff c a := by
  dsimp only
  let c := transposePoint hz hgz a ha
  have hc : 0<c := (div_pos hz (by positivity)).trans (transposePoint_spec hz hgz a ha).1.1
  obtain ⟨e,he,hnear⟩ := phase_local_radius hz hgz a ha
  have h : ∀ᶠ t in 𝓝 (0:ℝ), |t|<e := Metric.eventually_nhds_iff.mpr
    ⟨e,he,fun t ht => by simpa only [Real.dist_eq,sub_zero] using ht⟩
  have hleft : (fun t : ℝ => pressureConstant (c*Real.exp t)) =ᶠ[𝓝[Set.Iic 0] 0]
      (fun t => widthScore (a+1) (c*Real.exp t)) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [h] with t ht ht'
    have ht0 : t≤0 := ht'
    by_cases hh : t=0
    · subst t
      rw [Real.exp_zero,mul_one]
      exact pressureConstant_eq_winner hc ((transposePoint_winners hz hgz a ha (a+1)).mpr (Or.inr rfl))
    · have ht1 : c*Real.exp t<c := by
        have hd := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (lt_of_le_of_ne ht0 hh)) hc
        simpa using hd
      exact pressureConstant_eq_winner (mul_pos hc (Real.exp_pos _))
        (((transpose_local_direction hz hgz a ha _ (hnear t ht)).1 ht1 (a+1)).mpr rfl)
  have hright : (fun t : ℝ => pressureConstant (c*Real.exp t)) =ᶠ[𝓝[Set.Ici 0] 0]
      (fun t => widthScore a (c*Real.exp t)) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [h] with t ht ht'
    have ht0 : 0≤t := ht'
    by_cases hh : t=0
    · subst t
      rw [Real.exp_zero,mul_one]
      exact pressureConstant_eq_winner hc ((transposePoint_winners hz hgz a ha a).mpr (Or.inl rfl))
    · have ht1 : c<c*Real.exp t := by
        have hd := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (lt_of_le_of_ne ht0 (Ne.symm hh))) hc
        simpa using hd
      exact pressureConstant_eq_winner (mul_pos hc (Real.exp_pos _))
        (((transpose_local_direction hz hgz a ha _ (hnear t ht)).2 ht1 a).mpr rfl)
  have hD := transition_slopes_strict_jump hz hgz ha
  exact ⟨hD.1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hleft (by simp),
    hD.2.1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hright (by simp),hD.2.2⟩

noncomputable def unweightedEventFraction (n : ℕ) (B : Finset ℕ→Prop) : ℝ := by
  classical
  exact (((sidonFamily n).filter B).card:ℝ)/(sidonFamily n).card

theorem weightedEvent_one_eq_fraction (n : ℕ) (B : Finset ℕ→Prop) :
    weightedEvent n 1 B = unweightedEventFraction n B := by
  classical
  simp [weightedEvent,partition,nsmul_eq_mul,unweightedEventFraction]

#print axioms weighted_sidon_pressure
#print axioms actual_pressure_corner
end OSP.WeightedSidon
