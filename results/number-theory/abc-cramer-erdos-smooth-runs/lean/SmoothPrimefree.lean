import SmoothSharp
open Filter Topology
namespace OSP.Erdos961
theorem primefree_gap {n L p₀ P : ℕ} {γ g : ℝ} (hγ : 0 < γ) (hg : 0 ≤ g)
    (hP : P.Prime) (hp₀ : p₀ ≤ P) (hn : P < n) (hL : 0 < L) (h : ∀ i < L, ¬ (n+i).Prime)
    (primeGap : ∀ p q : ℕ, p₀ ≤ p → consecutivePrime p q →
      ((q-p : ℕ) : ℝ) ≤ g*(Real.log (p : ℝ))^γ) :
    (L : ℝ) ≤ g*(Real.log (n : ℝ))^γ := by
  have hk2 : 2 ≤ P := hP.two_le
  obtain ⟨p,q,hc,hpn,hnq⟩ := bracket (by omega) hL h
  have hp0 : p₀ ≤ p := by
    by_contra ht
    have hh := hc.2.2.2 P hP (by omega)
    omega
  have hp : p.Prime := hc.1
  have hlog : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpn.le)
  calc
    _ ≤ ((q-p : ℕ) : ℝ) := by exact_mod_cast (show L ≤ q-p by omega)
    _ ≤ _ := primeGap p q hp0 hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (prime_log_nonneg hp) hlog hγ.le) hg




noncomputable def blockCoefficient (γ C t : ℝ) : ℝ :=
  (1-t)/((1+t)^2*(C+t)^(1/γ))

theorem blockCoefficient_continuous {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    ContinuousAt (blockCoefficient γ C) 0 := by
  unfold blockCoefficient
  have hc : ContinuousAt (fun t : ℝ => (C+t)^(1/γ)) 0 :=
    (Real.continuous_rpow_const (show 0 ≤ 1/γ by positivity)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
  have hd : ContinuousAt (fun t : ℝ => (1+t)^2*(C+t)^(1/γ)) 0 :=
    ((continuous_const.add continuous_id).pow 2).continuousAt.mul hc
  exact (continuous_const.sub continuous_id).continuousAt.div hd
    (by simp; exact (Real.rpow_pos_of_pos hC _).ne')

theorem primefree_cutoff_perturbed (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C t : ℝ} (hγ : 0 < γ) (hC : 0 < C) (ht : 0 < t) (ht1 : t < 1)
    (gaps : PrimeGapUpper γ C) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n ≥ L, (∀ i < L, ¬ (n+i).Prime) →
      ∀ y : ℕ, (∀ i < L, smooth y (n+i)) →
      blockCoefficient γ C t * (L:ℝ)^(1+1/γ) ≤ (y:ℝ) := by
  obtain ⟨p₀,hp₀⟩ := gaps t ht
  obtain ⟨P,hP,hPP⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨k₁,L₁,K,hK,ha⟩ := block_average st pnt ht ht1.le
  let g := C+t
  have hg : 0 < g := by dsimp [g]; positivity
  let u := 1/γ
  have hu : 0 < u := by dsimp [u]; positivity
  have hgg : 0 < g^u := Real.rpow_pos_of_pos hg _
  have hpos : 0 < 1-t := by linarith
  have hhpos : 0 < blockCoefficient γ C t := by unfold blockCoefficient; positivity
  obtain ⟨L₂,hl⟩ := log_cost_small hu hK (show 0 < t/(g^u) by positivity)
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (show 0 < 1+u by positivity)).eventually_ge_atTop
     (((k₁:ℝ)+1)/blockCoefficient γ C t))
  obtain ⟨B,hB⟩ := exists_nat_gt X
  refine ⟨max (max L₁ L₂) (max (P+1) B),?_⟩
  intro L hL n hn hp y hy
  have hL₁ : L₁ ≤ L := by omega
  have hL₂ : L₂ ≤ L := by omega
  have hpL : P < L := by omega
  have hLn : 0 < L := by omega
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hLn
  have hBn : B ≤ L := by omega
  have hLarge := (div_le_iff₀ hhpos).mp (hX (L:ℝ) (hB.le.trans (by exact_mod_cast hBn)))
  have hlog0 : 0 ≤ Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hGap := primefree_gap hγ hg.le hPP hP (hpL.trans_le hn) hLn hp hp₀
  have hGap' : (L : ℝ)^u ≤ g^u*Real.log (n : ℝ) := by
    have hh := Real.rpow_le_rpow hLr.le hGap hu.le
    rw [Real.mul_rpow hg.le (Real.rpow_nonneg hlog0 _), ← Real.rpow_mul hlog0] at hh
    have hgu : γ*u = 1 := by dsimp [u]; field_simp
    simpa [hgu] using hh
  let z := max y k₁
  have hz : ∀ i < L, smooth z (n+i) :=
    fun i hi q hq hq' => (hy i hi q hq hq').trans (le_max_left _ _)
  have hABC := ha z (le_max_right _ _) n L hL₁ (hL₁.trans hn) hz
  have hcost := hl L hL₂
  have hfloor : (1-t)*(L:ℝ)^u*(L:ℝ) ≤ (1+t)^2*g^u*(z:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hGap' hLr.le
    have h₂ := mul_le_mul_of_nonneg_left hABC hgg.le
    have h₃ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hgg).mp (by
        calc
          (6*Real.log (L : ℝ)+3*K) ≤ (t/g^u)*(L : ℝ)^u := hcost
          _ = (t*(L : ℝ)^u)/(g^u) := by ring)) hLr.le
    linarith only [h₁,h₂,h₃]
  have hzbound : blockCoefficient γ C t * (L:ℝ)^(1+u) ≤ (z:ℝ) := by
    unfold blockCoefficient
    change (1-t)/((1+t)^2*g^u)*(L:ℝ)^(1+u) ≤ (z:ℝ)
    rw [Real.rpow_add hLr, Real.rpow_one, div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (1+t)^2*g^u by positivity)).mpr
    convert hfloor using 1 <;> first | rfl | ring
  have hybig : k₁ ≤ y := by
    by_contra! hy'
    have he : z = k₁ := max_eq_right hy'.le
    rw [he] at hzbound
    nlinarith only [hLarge,hzbound]
  simpa only [z, max_eq_left hybig] using hzbound

theorem primefree_cutoff (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C A : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hA : A < 1/C^(1/γ))
    (gaps : PrimeGapUpper γ C) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n ≥ L, (∀ i < L, ¬ (n+i).Prime) →
      ∀ y : ℕ, (∀ i < L, smooth y (n+i)) → A*(L:ℝ)^(1+1/γ) ≤ (y:ℝ) := by
  have h0 : A < blockCoefficient γ C 0 := by simpa [blockCoefficient] using hA
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), A < blockCoefficient γ C t :=
    (blockCoefficient_continuous hγ hC).tendsto.eventually_const_lt h0
  obtain ⟨r,hr,hB⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let t := min (r/2) (1/2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htd : A < blockCoefficient γ C t := by
    apply hB
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨L₀,hL₀⟩ := primefree_cutoff_perturbed st pnt hγ hC ht ht1 gaps
  refine ⟨L₀,fun L hL n hn hp y hy => ?_⟩
  exact (mul_le_mul_of_nonneg_right htd.le (Real.rpow_nonneg (by positivity) _)).trans
    (hL₀ L hL n hn hp y hy)

#print axioms primefree_cutoff
end OSP.Erdos961

