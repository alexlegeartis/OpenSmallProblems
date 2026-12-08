import SmoothPairs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped BigOperators
open Filter Topology
namespace OSP.Erdos961

/-- Only the upper half of the usual prime number theorem for Chebyshev's theta. -/
def ThetaUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, theta k ≤ (1+ε)*(k : ℝ)

/-- The upper-limit formulation of a consecutive prime gap coefficient. -/
def PrimeGapUpper (γ C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p q : ℕ, p₀ ≤ p → consecutivePrime p q →
    ((q-p : ℕ) : ℝ) ≤ (C+ε)*(Real.log (p : ℝ))^γ

theorem finite_gap {k n L p₀ P : ℕ} {γ g : ℝ} (hγ : 0 < γ) (hg : 0 ≤ g)
    (hP : P.Prime) (hp₀ : p₀ ≤ P) (hk : P ≤ k) (hL : 0 < L) (h : smoothRun k n L)
    (primeGap : ∀ p q : ℕ, p₀ ≤ p → consecutivePrime p q →
      ((q-p : ℕ) : ℝ) ≤ g*(Real.log (p : ℝ))^γ) :
    (L : ℝ) ≤ g*(Real.log (n : ℝ))^γ := by
  have hn := h.1
  have hk2 : 2 ≤ k := hP.two_le.trans hk
  obtain ⟨p,q,hc,hpn,hnq⟩ := bracket (by omega) hL (fun i hi hp =>
    (not_le_of_gt (by omega : k < n+i)) (h.2 i hi (n+i) hp dvd_rfl))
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


theorem averaged_with_slack (abc : ClassicalABC) (pnt : ThetaUpper)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ k₀ L₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ k ≥ k₀, ∀ n L, L₀ ≤ L → smoothRun k n L →
        (L : ℝ)*Real.log (n : ℝ) ≤
          ((2+t)*(1+t)^2)*(k : ℝ) + 6*(L : ℝ)*Real.log (L : ℝ) + 3*K*(L : ℝ) := by
  obtain ⟨K,hK,ha⟩ := abc t ht
  obtain ⟨k₀,hθ⟩ := pnt t ht
  obtain ⟨B,hB⟩ := exists_nat_gt (1/t)
  refine ⟨k₀,2*(B+1),K,hK,?_⟩
  intro k hk n L hL h
  have hL0 : 0 < L := by omega
  have hh := adjacent_average h hL0 ht.le (fun a ha' => abc_adjacent a ha ha')
  have hf : (L : ℝ) ≤ (2+t)*((L/2 : ℕ) : ℝ) := by
    have hg : (B : ℝ) ≤ ((L/2 : ℕ) : ℝ) := by exact_mod_cast (show B ≤ L/2 by omega)
    have hB' : 1 < t*(B : ℝ) := by
      have hh := (div_lt_iff₀ ht).mp hB
      exact mul_comm (B:ℝ) t ▸ hh
    have h1 := mul_le_mul_of_nonneg_left hg ht.le
    have h2 : (L : ℝ) ≤ 2*((L/2 : ℕ) : ℝ)+1 := by exact_mod_cast (show L ≤ 2*(L/2)+1 by omega)
    nlinarith
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := h.1; omega))
  have hLL : 0 ≤ (L : ℝ)*Real.log (L : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hL0))
  have hB6 : (2+t)*(1+t) ≤ 6 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hthird : ((L/2 : ℕ) : ℝ)*(2+t) ≤ 3*(L : ℝ) := by
    have hh : ((L/2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L 2
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (by nlinarith)
  calc
    _ ≤ (2+t)*(((L/2 : ℕ) : ℝ)*Real.log (n : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hf hlog
    _ ≤ (2+t)*((1+t)*(theta k + (L : ℝ)*Real.log (L : ℝ))+((L/2 : ℕ) : ℝ)*K) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      have hTheta := mul_le_mul_of_nonneg_left (hθ k hk)
        (show 0 ≤ (2+t)*(1+t) by positivity)
      have hLog := mul_le_mul_of_nonneg_right hB6 hLL
      have hConst := mul_le_mul_of_nonneg_right hthird hK
      nlinarith

theorem log_cost_small {u K δ : ℝ} (hu : 0 < u) (_hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, 6*Real.log (L : ℝ)+3*K ≤ δ*(L : ℝ)^u := by
  have hlog := (isLittleO_log_rpow_atTop hu).bound (show 0 < δ/12 by positivity)
  have hc : ∀ᶠ x : ℝ in atTop, 6*K/δ ≤ x^u :=
    (tendsto_rpow_atTop hu).eventually_ge_atTop _
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (hlog.and hc)
  obtain ⟨B,hB⟩ := exists_nat_gt (max x₀ 1)
  refine ⟨B,?_⟩
  intro L hL
  have hLB : (B : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1 : 1 ≤ (L : ℝ) := (le_max_right _ _).trans (hB.le.trans hLB)
  have hx : x₀ ≤ (L : ℝ) := (le_max_left _ _).trans (hB.le.trans hLB)
  obtain ⟨hl,hc'⟩ := hx₀ L hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ (L : ℝ)) _)] at hl
  have hh := (div_le_iff₀ hδ).mp hc'
  nlinarith


noncomputable def perturbedConstant (γ C t : ℝ) : ℝ :=
  ((((2+t)*(1+t)^2)*((C+t)^(1/γ)))/(1-t))^(γ/(γ+1))

theorem perturbed_positive {γ C t : ℝ} (_hγ : 0 < γ) (hC : 0 ≤ C)
    (ht : 0 < t) (ht1 : t < 1) : 0 < perturbedConstant γ C t := by
  unfold perturbedConstant
  have hh : 0 < 1-t := by linarith
  positivity

theorem smoothRun_perturbed (abc : ClassicalABC) (pnt : ThetaUpper)
    {γ C t : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t < 1)
    (gaps : PrimeGapUpper γ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n L, smoothRun k n L →
      (L : ℝ) ≤ perturbedConstant γ C t * (k : ℝ)^(γ/(γ+1)) := by
  obtain ⟨p₀,hp₀⟩ := gaps t ht
  obtain ⟨P,hP,hPP⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨k₁,L₁,K,hK,ha⟩ := averaged_with_slack abc pnt ht ht1.le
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
      perturbedConstant γ C t * x^v := by
    have hc := perturbed_positive hγ hC ht ht1
    filter_upwards [(tendsto_rpow_atTop hv).eventually_ge_atTop
      (((max L₁ L₂ : ℕ) : ℝ)/perturbedConstant γ C t)] with x hx
    exact by simpa [mul_comm] using (div_le_iff₀ hc).mp hx
  obtain ⟨X,hX⟩ := eventually_atTop.mp hxx
  obtain ⟨N,hN⟩ := exists_nat_gt X
  refine ⟨max (max P k₁) N,?_⟩
  intro k hk n L h
  have hkP : P ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkk : k₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  by_cases hL : max L₁ L₂ ≤ L
  · have hL₁ := (le_max_left L₁ L₂).trans hL
    have hL₂ := (le_max_right L₁ L₂).trans hL
    by_cases hL0 : L = 0
    · simp only [hL0, Nat.cast_zero]
      exact mul_nonneg (perturbed_positive hγ hC ht ht1).le (Real.rpow_nonneg (by positivity) _)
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
    have hABC := ha k hkk n L hL₁ h
    let A : ℝ := (2+t)*(1+t)^2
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
  · have hkN : N ≤ k := (le_max_right _ _).trans hk
    have hkX : X ≤ (k : ℝ) := hN.le.trans (by exact_mod_cast hkN)
    exact (show (L : ℝ) ≤ ((max L₁ L₂ : ℕ) : ℝ) by exact_mod_cast (show L ≤ max L₁ L₂ by omega)).trans (hX _ hkX)


theorem perturbed_zero {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) :
    perturbedConstant γ C 0 = (2^γ*C)^(1/(1+γ)) := by
  unfold perturbedConstant
  simp only [add_zero, one_pow, mul_one, sub_zero, div_one]
  rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)) (by positivity), Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^γ) hC,
    ← Real.rpow_mul hC, ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ))]
  congr 1 <;> field_simp <;> ring_nf

theorem perturbed_continuous {γ C : ℝ} (hγ : 0 < γ) :
    ContinuousAt (perturbedConstant γ C) 0 := by
  unfold perturbedConstant
  have hc : ContinuousAt (fun t : ℝ => (C+t)^(1/γ)) 0 :=
    (Real.continuous_rpow_const (show 0 ≤ 1/γ by positivity)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
  have hnum : ContinuousAt (fun t : ℝ => ((2+t)*(1+t)^2)*((C+t)^(1/γ))) 0 :=
    (((continuous_const.add continuous_id).mul ((continuous_const.add continuous_id).pow 2)).continuousAt).mul hc
  have hdiv := hnum.div (continuous_const.sub continuous_id).continuousAt
    (show (1-(0:ℝ)) ≠ 0 by norm_num)
  exact (Real.continuous_rpow_const (show 0 ≤ γ/(γ+1) by positivity)).continuousAt.comp hdiv

theorem run_bound_above_constant (abc : ClassicalABC) (pnt : ThetaUpper)
    {γ C D : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hD : (2^γ*C)^(1/(1+γ)) < D)
    (gaps : PrimeGapUpper γ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n L, smoothRun k n L →
      (L : ℝ) ≤ D*(k : ℝ)^(γ/(γ+1)) := by
  have hc := (perturbed_continuous (C:=C) hγ).tendsto
  have h0 : perturbedConstant γ C 0 < D := (perturbed_zero hγ hC).trans_lt hD
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), perturbedConstant γ C t < D :=
    hc.eventually_lt_const h0
  obtain ⟨r,hr,hB⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let t := min (r/2) (1/2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htd : perturbedConstant γ C t < D := by
    apply hB
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k₀,hk₀⟩ := smoothRun_perturbed abc pnt hγ hC ht ht1 gaps
  refine ⟨k₀,fun k hk n L h => (hk₀ k hk n L h).trans ?_⟩
  exact mul_le_mul_of_nonneg_right htd.le (Real.rpow_nonneg (by positivity) _)

#print axioms smoothRun_perturbed
#print axioms run_bound_above_constant
end OSP.Erdos961
