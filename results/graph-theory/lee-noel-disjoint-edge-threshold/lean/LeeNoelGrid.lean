import LeeNoelApprox
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

theorem one_div_small {b : ℝ} (hb : 0 < b) : ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ) ∧ 1/(k:ℝ) ≤ b := by
  obtain ⟨N,hN⟩ := exists_nat_ge (max 1 (1/b))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith [le_max_left (1:ℝ) (1/b)]
  refine ⟨hk0,(div_le_iff₀ hk0).2 ?_⟩
  linarith only [(div_le_iff₀ hb).1 ((le_max_right (1:ℝ) (1/b)).trans (hN.trans hk'))]

theorem ceil_grid {k : ℕ} (hk : 0 < (k:ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (⌈(k:ℝ)*t⌉₊:ℝ)/(k:ℝ) ∧ (⌈(k:ℝ)*t⌉₊:ℝ)/(k:ℝ) < t+1/(k:ℝ) := by
  constructor
  · exact (le_div_iff₀ hk).2 (by simpa only [mul_comm] using Nat.le_ceil ((k:ℝ)*t))
  · apply (div_lt_iff₀ hk).2
    rw [add_mul,div_mul_cancel₀ _ hk.ne',mul_comm t]
    exact Nat.ceil_lt_add_one (mul_nonneg hk.le ht)

theorem witnesses_of_strict {k : ℕ} (hk : 0 < k) {x A B r : ℝ}
    (ha : 0 ≤ red x A r) (hb : 0 ≤ blue x B r) (h : strict x A B r) :
    witnesses k x A B r := by
  have ha' := pow_lt_one₀ ha h.1 hk.ne'
  have hb' := pow_lt_one₀ hb h.2 hk.ne'
  unfold witnesses
  linarith

theorem upper_grid {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < R) (W : Graphon)
    (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3))
    (hR : red (profile W).x (A (profile W)) ρ = 1)
    (hB : blue (profile W).x (B (profile W)) ρ = 1) :
    ∃ C > 0, ∀ᶠ (k : ℕ) in atTop, ∃ l : ℕ,
      (l:ℝ)/(k:ℝ) ≤ ρ+C/(k:ℝ) ∧ (l:ℝ)/(k:ℝ) ≤ R ∧
      ∃ W' : Graphon, witnesses k (profile W').x (A (profile W')) (B (profile W')) (l/(k:ℝ)) := by
  obtain ⟨Ct,hCt,e0,he,b,hb,hd⟩ := uniform_descent_tube
  let C := 100*Ct+1
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min (b/100) (min (ρ/C) ((R-ρ)/C))
  have hε : 0 < ε := lt_min (div_pos hb (by norm_num)) (lt_min (div_pos hρ.1 hC)
    (div_pos (sub_pos.mpr hρ.2) hC))
  refine ⟨C,hC,?_⟩
  filter_upwards [one_div_small hε] with k hk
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
    apply witnesses_of_strict hk0 _ _ hstrict
    · rw [red_exp_log hxx' ha']; exact (Real.exp_pos _).le
    · rw [blue_exp_log hxx' hb']; exact (Real.exp_pos _).le

#print axioms upper_grid
end
end OSP.LeeNoel
