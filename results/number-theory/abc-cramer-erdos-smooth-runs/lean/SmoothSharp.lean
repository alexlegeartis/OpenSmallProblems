import SmoothBlocks
import SmoothMain
open Filter Topology
namespace OSP.Erdos961
noncomputable def sharpPerturbedConstant (γ C t : ℝ) : ℝ :=
  ((((1+t)^2)*((C+t)^(1/γ)))/(1-t))^(γ/(γ+1))

theorem sharp_perturbed_positive {γ C t : ℝ} (_hγ : 0 < γ) (hC : 0 ≤ C)
    (ht : 0 < t) (ht1 : t < 1) : 0 < sharpPerturbedConstant γ C t := by
  unfold sharpPerturbedConstant
  have hh : 0 < 1-t := by linarith
  positivity

theorem sharp_smoothRun_perturbed (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C t : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t < 1)
    (gaps : PrimeGapUpper γ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n L, smoothRun k n L →
      (L : ℝ) ≤ sharpPerturbedConstant γ C t * (k : ℝ)^(γ/(γ+1)) := by
  obtain ⟨p₀,hp₀⟩ := gaps t ht
  obtain ⟨P,hP,hPP⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨k₁,L₁,K,hK,ha⟩ := block_average st pnt ht ht1.le
  let g := C+t
  have hg : 0 < g := by dsimp [g]; positivity
  let u := 1/γ
  have hu : 0 < u := by dsimp [u]; positivity
  let v := γ/(γ+1)
  have hv : 0 < v := by dsimp [v]; positivity
  have huv : (1+u)*v = 1 := by dsimp [u,v]; field_simp
  have hgg : 0 < g^u := Real.rpow_pos_of_pos hg _
  obtain ⟨L₂,hl⟩ := log_cost_small hu hK (show 0 < t/(g^u) by positivity)
  have hxx : ∀ᶠ x : ℝ in atTop, ((max L₁ L₂ : ℕ) : ℝ) ≤
      sharpPerturbedConstant γ C t * x^v := by
    have hc := sharp_perturbed_positive hγ hC ht ht1
    filter_upwards [(tendsto_rpow_atTop hv).eventually_ge_atTop
      (((max L₁ L₂ : ℕ) : ℝ)/sharpPerturbedConstant γ C t)] with x hx
    exact by simpa [mul_comm] using (div_le_iff₀ hc).mp hx
  obtain ⟨X,hX⟩ := eventually_atTop.mp hxx
  obtain ⟨N,hN⟩ := exists_nat_gt X
  refine ⟨max (max (max P k₁) N) L₁,?_⟩
  intro k hk n L h
  have hkBase := (le_max_left (max (max P k₁) N) L₁).trans hk
  have hn₁ : L₁ ≤ n := ((le_max_right _ _).trans hk).trans h.1.le
  have hkP : P ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hkBase)
  have hkk : k₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hkBase)
  by_cases hL : max L₁ L₂ ≤ L
  · have hL₁ := (le_max_left L₁ L₂).trans hL
    have hL₂ := (le_max_right L₁ L₂).trans hL
    by_cases hL0 : L = 0
    · simp only [hL0, Nat.cast_zero]
      exact mul_nonneg (sharp_perturbed_positive hγ hC ht ht1).le (Real.rpow_nonneg (by positivity) _)
    have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    have hLr : 0 < (L : ℝ) := by exact_mod_cast hLpos
    have hn : 1 ≤ n := by have := h.1; omega
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hGap := finite_gap hγ hg.le hPP hP hkP hLpos h hp₀
    have hGap' : (L : ℝ)^u ≤ g^u*Real.log (n : ℝ) := by
      have hh := Real.rpow_le_rpow hLr.le hGap hu.le
      rw [Real.mul_rpow hg.le (Real.rpow_nonneg hlog0 _), ← Real.rpow_mul hlog0] at hh
      have hgu : γ*u = 1 := by dsimp [u]; field_simp
      simpa [hgu] using hh
    have hcost := hl L hL₂
    have hABC := ha k hkk n L hL₁ hn₁ h.2
    let A : ℝ := (1+t)^2
    have hA : 0 < A := by dsimp [A]; positivity
    have hfloor :
        (1-t)*(L : ℝ)^u*(L : ℝ) ≤ A*g^u*(k : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_right hGap' hLr.le
      have h₂ := mul_le_mul_of_nonneg_left hABC hgg.le
      have h₃ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hgg).mp (by
        calc
          (6*Real.log (L : ℝ)+3*K) ≤ (t/g^u)*(L : ℝ)^u := hcost
          _ = (t*(L : ℝ)^u)/(g^u) := by ring)) hLr.le
      dsimp [A]
      linarith only [h₁,h₂,h₃]
    have hpos : 0 < 1-t := by linarith
    have hpow : (L : ℝ)^(1+u) ≤ (A*g^u/(1-t))*(k : ℝ) := by
      rw [Real.rpow_add hLr,Real.rpow_one]
      have hh : ((L : ℝ)*(L : ℝ)^u) * (1-t) ≤ A*g^u*(k : ℝ) := by
        convert hfloor using 1; ring
      have hh' := (le_div_iff₀ hpos).mpr hh
      calc
        _ ≤ _ := hh'
        _ = _ := by ring
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hLr.le _) hpow hv.le
    rw [← Real.rpow_mul hLr.le,huv,Real.rpow_one,Real.mul_rpow (by positivity) (by positivity)] at hh
    exact hh
  · have hkN : N ≤ k := (le_max_right _ _).trans hkBase
    have hkX : X ≤ (k : ℝ) := hN.le.trans (by exact_mod_cast hkN)
    exact (show (L : ℝ) ≤ ((max L₁ L₂ : ℕ) : ℝ) by exact_mod_cast (show L ≤ max L₁ L₂ by omega)).trans (hX _ hkX)


theorem sharp_perturbed_zero {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) :
    sharpPerturbedConstant γ C 0 = C^(1/(1+γ)) := by
  unfold sharpPerturbedConstant
  simp only [add_zero, one_pow, one_mul, sub_zero, div_one]
  rw [← Real.rpow_mul hC]
  congr 1; field_simp; ring_nf

theorem sharp_perturbed_continuous {γ C : ℝ} (hγ : 0 < γ) :
    ContinuousAt (sharpPerturbedConstant γ C) 0 := by
  unfold sharpPerturbedConstant
  have hc : ContinuousAt (fun t : ℝ => (C+t)^(1/γ)) 0 :=
    (Real.continuous_rpow_const (show 0 ≤ 1/γ by positivity)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
  have hnum : ContinuousAt (fun t : ℝ => ((1+t)^2)*((C+t)^(1/γ))) 0 :=
    ((continuous_const.add continuous_id).pow 2).continuousAt.mul hc
  have hdiv := hnum.div (continuous_const.sub continuous_id).continuousAt
    (show (1-(0:ℝ)) ≠ 0 by norm_num)
  exact (Real.continuous_rpow_const (show 0 ≤ γ/(γ+1) by positivity)).continuousAt.comp hdiv

theorem sharp_run_bound_above_constant (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C D : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hD : C^(1/(1+γ)) < D)
    (gaps : PrimeGapUpper γ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n L, smoothRun k n L →
      (L : ℝ) ≤ D*(k : ℝ)^(γ/(γ+1)) := by
  have hc := (sharp_perturbed_continuous (C:=C) hγ).tendsto
  have h0 : sharpPerturbedConstant γ C 0 < D := (sharp_perturbed_zero hγ hC).trans_lt hD
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), sharpPerturbedConstant γ C t < D :=
    hc.eventually_lt_const h0
  obtain ⟨r,hr,hB⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let t := min (r/2) (1/2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htd : sharpPerturbedConstant γ C t < D := by
    apply hB
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k₀,hk₀⟩ := sharp_smoothRun_perturbed st pnt hγ hC ht ht1 gaps
  refine ⟨k₀,fun k hk n L h => (hk₀ k hk n L h).trans ?_⟩
  exact mul_le_mul_of_nonneg_right htd.le (Real.rpow_nonneg (by positivity) _)

#print axioms sharp_smoothRun_perturbed
#print axioms sharp_run_bound_above_constant
/-- Uniform upper limsup statement in its equivalent eventual-slack form. -/
theorem erdos961_improved_upper (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (gaps : PrimeGapUpper γ C) :
    ∀ D : ℝ, C^(1/(1+γ)) < D →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, (erdosF k : ℝ) ≤ D*(k : ℝ)^(γ/(γ+1)) := by
  intro D hD
  let A := C^(1/(1+γ))
  let D' := (A+D)/2
  have hD' : A < D' := by dsimp [D']; linarith
  have hDiff : 0 < D-D' := by dsimp [D']; linarith
  obtain ⟨k₁,hk₁⟩ := sharp_run_bound_above_constant st pnt hγ hC hD' gaps
  have hv : 0 < γ/(γ+1) := by positivity
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hv).eventually_ge_atTop (1/(D-D')))
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine ⟨max k₁ N,?_⟩
  intro k hk
  have hkB : B ≤ (k : ℝ) := hN.le.trans (by exact_mod_cast ((le_max_right k₁ N).trans hk))
  have h := hB _ hkB
  have h1 : 1 ≤ (D-D')*(k : ℝ)^(γ/(γ+1)) := by
    simpa [mul_comm] using (div_le_iff₀ hDiff).mp h
  obtain ⟨n,hn⟩ := erdosF_min (show erdosF k-1 < erdosF k from Nat.sub_lt (erdosF_pos k) (by decide))
  have hh := hk₁ k ((le_max_left k₁ N).trans hk) n (erdosF k-1) hn
  have hcast : ((erdosF k-1 : ℕ) : ℝ)+1 = (erdosF k : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (erdosF_pos k))
  nlinarith only [h1,hh,hcast]

#print axioms erdos961_improved_upper
end OSP.Erdos961

