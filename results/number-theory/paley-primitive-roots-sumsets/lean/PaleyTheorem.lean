import PaleyEventually
set_option linter.style.haveILetI false
open Filter Topology
open scoped Pointwise BigOperators
namespace OSP.Paley

noncomputable def rootWeight (p : ℕ) : ℝ := (2:ℝ)^((p-1).primeFactors.card)

/-- Mertens' totient lower bound and the standard uniform bound for ω(p−1). -/
def DensityInputs (c U : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    c ≤ Real.log (Real.log (p:ℝ))*primitiveDensity p ∧
    Real.log (rootWeight p) ≤ U*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))

/-- The primitive and quadratic shift estimates, with an explicit error order. -/
def WeilShifts (K : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ T : Finset (ZMod p),
    |((shiftAll (primitives p) T).card:ℝ)-(p:ℝ)*(primitiveDensity p)^T.card| ≤
      K*T.card*(p:ℝ)^(1/2:ℝ)*(rootWeight p)^T.card ∧
    ((shiftAll (nonresidues p) T).card:ℝ) ≤
      (p:ℝ)*(1/2)^T.card+K*(p:ℝ)^(1/2:ℝ)*T.card

/-- Quadratic Paley character sum bound at the one fixed cutoff ε. -/
def QuadraticPaley (ε δ : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ A B : Finset (ZMod p),
    (p:ℝ)^ε < A.card → (p:ℝ)^ε < B.card →
    |∑ a ∈ A, ∑ b ∈ B, (quadraticChar (ZMod p) (a+b):ℝ)| ≤
      (p:ℝ)^(-δ)*((A.card:ℝ)*(B.card:ℝ))

theorem rootWeight_ge_one (p : ℕ) : 1 ≤ rootWeight p := by
  unfold rootWeight
  exact one_le_pow₀ (by norm_num)

theorem largest_primitive_sumset {c U K ε δ : ℝ}
    (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 < K)
    (hε : ε < 1/2) (hδ : 0 < δ)
    (dens : DensityInputs c U) (weil : WeilShifts K) (paley : QuadraticPaley ε δ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ A B, optimal (primitives p) A B) ∧
      ∀ A B : Finset (ZMod p), optimal (primitives p) A B →
        min A.card B.card = 2 ∧
        |((A+B).card:ℝ)-(p:ℝ)*(2*(primitiveDensity p)^2-(primitiveDensity p)^3)| ≤
          9*K*(p:ℝ)^(1/2:ℝ)*(rootWeight p)^3 := by
  have hNb := tendsto_natCast_atTop_atTop.eventually (eventually_numeric_budgets hc hU hK hε)
  filter_upwards [hNb,dens,weil,paley,eventually_ge_atTop (3:ℕ)] with p hb hd hW hp h3 hpF
  letI : Fact p.Prime := hpF
  let x := (p:ℝ)
  let a := primitiveDensity p
  let W := rootWeight p
  have hWp : 1 ≤ W := rootWeight_ge_one p
  have hx : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < p by omega)
  have hx₀ : 0 ≤ x := by positivity
  obtain ⟨hd₁,hd₂⟩ := hd hpF.out
  obtain ⟨L,R,hL,hLa,hmass,he,hm,hC⟩ := hb a W hd₁ hWp hd₂
  let E₂ := 3*K*x^(1/2:ℝ)*W^3
  let E := K*L*x^(1/2:ℝ)*W^L
  let H := K*x^(1/2:ℝ)
  let C : ℕ := ⌊x^ε⌋₊
  have hEL : ∀ r s : ℕ, r ≤ s →
      K*r*x^(1/2:ℝ)*W^r ≤ K*s*x^(1/2:ℝ)*W^s := by
    intro r s hrs
    have hh : (r:ℝ) ≤ s := by exact_mod_cast hrs
    have hm := pow_le_pow_right₀ hWp hrs
    have hrw := mul_le_mul hh hm (by positivity : 0 ≤ W^r) (by positivity : (0:ℝ) ≤ s)
    have h := mul_le_mul_of_nonneg_left hrw (show 0 ≤ K*x^(1/2:ℝ) by positivity)
    linarith only [h]
  have h₂E : E₂ ≤ E := by
    have h := hEL 3 L (by omega)
    dsimp [E₂,E]
    norm_num at h
    linarith only [h]
  have hbud : Budget p L R C E₂ E H :=
    budget_of_simple p (by omega) hL hLa (by dsimp [E]; positivity) (by dsimp [H]; positivity)
      h₂E hmass he hm hC
  have hq : x^(-δ) < 1 := by
    rw [← Real.rpow_zero x]
    exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  have h₂ (T : Finset (ZMod p)) (ht : T.card ≤ 3) :
      |((shiftAll (primitives p) T).card:ℝ)-x*a^T.card| ≤ E₂ := by
    have h := hEL T.card 3 ht
    have hh := (hW T).1.trans h
    dsimp [E₂]
    norm_num at hh
    linarith only [hh]
  have hE (T : Finset (ZMod p)) (ht : T.card ≤ L) :
      |((shiftAll (primitives p) T).card:ℝ)-x*a^T.card| ≤ E :=
    (hW T).1.trans (hEL T.card L ht)
  have hN (T : Finset (ZMod p)) :
      ((shiftAll (nonresidues p) T).card:ℝ) ≤ x*(1/2)^T.card+H*T.card := (hW T).2
  have hh (A B : Finset (ZMod p)) (ha : C < A.card) (hb : C < B.card) :=
    hp A B ((Nat.floor_lt (Real.rpow_nonneg hx₀ _)).mp ha)
      ((Nat.floor_lt (Real.rpow_nonneg hx₀ _)).mp hb)
  obtain ⟨hEx,hOpt⟩ := finite_optimum p (by omega) hq hbud h₂ hE (fun T _ => hN T) hh
  refine ⟨hEx,fun A B h => ⟨(hOpt A B h).1,?_⟩⟩
  have h' := (hOpt A B h).2
  dsimp only [E₂,x,W] at h'
  linarith only [h']

#print axioms largest_primitive_sumset
end OSP.Paley

namespace OSP.Paley
open scoped Pointwise BigOperators

theorem eventually_small_error {c U K ρ : ℝ}
    (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 < K) (hρ : 0 < ρ)
    (dens : DensityInputs c U) :
    ∀ᶠ p : ℕ in atTop, p.Prime → 9*K*(p:ℝ)^(1/2:ℝ)*(rootWeight p)^3 ≤
      (ρ/2)*(p:ℝ)*primitiveDensity p := by
  have hlo := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_pow_le_rpow (18*K/(ρ*c)) (by positivity) 1 (by norm_num : (0:ℝ)<3/8))
  have hL := tendsto_natCast_atTop_atTop.eventually (eventually_select_cutoffs hc hU)
  have hV := tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [hlo,hL,hV,dens,eventually_ge_atTop (3:ℕ)] with p hlo hL hV hd h3 hp
  let x := (p:ℝ)
  let a := primitiveDensity p
  let w := rootWeight p
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < p by omega)
  have hv : 0 < Real.log x := by linarith
  have hwa := rootWeight_ge_one p
  obtain ⟨hdl,hdu⟩ := hd hp
  obtain ⟨L,R,hL₀,_,_,_,_,hWu⟩ := hL a w hdl hwa hdu
  have hW₃ := (pow_le_pow_right₀ hwa (show 3 ≤ L by omega)).trans hWu
  have hwa' : 0 < a := (by
    letI : Fact p.Prime := ⟨hp⟩
    exact (primitiveDensity_pos_le p (by omega)).1)
  have hVb : c ≤ Real.log x*a := hdl.trans (mul_le_mul_of_nonneg_right
    ((Real.log_le_sub_one_of_pos hv).trans (by linarith)) hwa'.le)
  have hlog := (div_le_iff₀ (show 0 < ρ*c by positivity)).mp (show (18*K*Real.log x)/(ρ*c) ≤ x^(3/8:ℝ) by
    simpa [x, div_mul_eq_mul_div] using hlo)
  have hh : 18*K ≤ ρ*a*x^(3/8:ℝ) := by
    apply le_of_mul_le_mul_right _ hv
    have h := mul_le_mul_of_nonneg_left hVb (show 0 ≤ ρ*x^(3/8:ℝ) by positivity)
    linarith only [h,hlog]
  have herror : 9*K*x^(1/2:ℝ)*w^3 ≤ 9*K*x^(5/8:ℝ) := by
    have hh' : x^(1/2:ℝ)*w^3 ≤ x^(5/8:ℝ) := by
      have h : x^(1/2:ℝ)*w^3 ≤ x^(1/2:ℝ)*x^(1/8:ℝ) :=
        mul_le_mul_of_nonneg_left hW₃ (by positivity)
      rw [← Real.rpow_add hx, show (1/2:ℝ)+1/8=5/8 by norm_num] at h
      exact h
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh' (show 0 ≤ 9*K by positivity)
  calc
    _ ≤ 9*K*x^(5/8:ℝ) := herror
    _ ≤ ((ρ*a/2)*x^(3/8:ℝ))*x^(5/8:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hx]
      norm_num
      ring

theorem paley_fraction_bound {c U K ε δ : ℝ}
    (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 < K) (hε : ε < 1/2) (hδ : 0 < δ)
    (dens : DensityInputs c U) (weil : WeilShifts K) (paley : QuadraticPaley ε δ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ A B : Finset (ZMod p),
      admissible (primitives p) A B →
      ((A+B).card:ℝ) ≤ (3/4+ρ)*((primitives p).card:ℝ) := by
  have hmall := largest_primitive_sumset hc hU hK hε hδ dens weil paley
  have hErr := eventually_small_error hc hU hK hρ dens
  obtain ⟨P,hP⟩ := exists_nat_gt (2+2/ρ)
  filter_upwards [hmall,hErr,eventually_ge_atTop P,eventually_ge_atTop (3:ℕ)]
    with p hmall he hp h3 hpF A B hab
  letI : Fact p.Prime := hpF
  obtain ⟨⟨X,Y,hmax⟩,heMax⟩ := hmall
  have hupper := (abs_le.mp (heMax X Y hmax).2).2
  have he := he hpF.out
  let a := primitiveDensity p
  have ha := primitiveDensity_pos_le p (by omega)
  have hpoly : 2*a-a^2 ≤ 3/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ (3/2:ℝ)-a by linarith [ha.2])]
  have hpoly' := mul_le_mul_of_nonneg_right hpoly (show 0 ≤ (p:ℝ)*a from mul_nonneg (by positivity) ha.1.le)
  have hcard := primitives_card p (by omega)
  have hpc : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have hExact : ((primitives p).card:ℝ) = ((p:ℝ)-1)*a := by
    have heq : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [hcard, ← heq]
    dsimp [a,primitiveDensity]
    field_simp
  have hLarge : 2+2/ρ ≤ (p:ℝ) := hP.le.trans (by exact_mod_cast hp)
  have hstep : ((3/4:ℝ)+ρ/2)*(p:ℝ) ≤ (3/4+ρ)*((p:ℝ)-1) := by
    have h := (div_le_iff₀ hρ).mp (show 2/ρ ≤ (p:ℝ)-2 by linarith)
    linarith only [h]
  have hstep' := mul_le_mul_of_nonneg_right hstep ha.1.le
  have hmax' : ((A+B).card:ℝ) ≤ (X+Y).card := by exact_mod_cast hmax.2 A B hab
  change ((X+Y).card:ℝ) - (p:ℝ)*(2*a^2-a^3) ≤ _ at hupper
  change _ ≤ (ρ/2)*(p:ℝ)*a at he
  rw [hExact]
  nlinarith only [hmax',hupper,he,hpoly',hstep']

theorem paley_indecomposable {c U K ε δ : ℝ}
    (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 < K) (hε : ε < 1/2) (hδ : 0 < δ)
    (dens : DensityInputs c U) (weil : WeilShifts K) (paley : QuadraticPaley ε δ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ A B : Finset (ZMod p),
      2 ≤ A.card → 2 ≤ B.card → A+B ≠ primitives p := by
  have hbound := paley_fraction_bound hc hU hK hε hδ dens weil paley (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [hbound,eventually_ge_atTop (3:ℕ)] with p hbound hp hpF A B hA hB he
  letI : Fact p.Prime := hpF
  have h := hbound A B ⟨hA,hB,he.le⟩
  rw [he] at h
  have hpos : 0 < ((primitives p).card:ℝ) := by
    rw [primitives_card p (by omega)]
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < p-1 by omega))
  linarith

#print axioms paley_fraction_bound
#print axioms paley_indecomposable
end OSP.Paley

namespace OSP.Paley
theorem largest_primitive_sumset_within {c U K ε : ℝ}
    (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 < K)
    (hε₀ : 0 < ε) (hε : ε < 1/2)
    (dens : DensityInputs c U) (weil : WeilShifts K) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ A B, optimalWithin (primitives p) A B ⌊(p:ℝ)^ε⌋₊) ∧
      ∀ A B : Finset (ZMod p), optimalWithin (primitives p) A B ⌊(p:ℝ)^ε⌋₊ →
        min A.card B.card = 2 ∧
        |((A+B).card:ℝ)-(p:ℝ)*(2*(primitiveDensity p)^2-(primitiveDensity p)^3)| ≤
          9*K*(p:ℝ)^(1/2:ℝ)*(rootWeight p)^3 := by
  have hNb := tendsto_natCast_atTop_atTop.eventually (eventually_numeric_budgets hc hU hK hε)
  have hCg := tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε₀).eventually_ge_atTop 2)
  filter_upwards [hNb,dens,weil,hCg,eventually_ge_atTop (3:ℕ)] with p hb hd hW hCg h3 hpF
  letI : Fact p.Prime := hpF
  let x := (p:ℝ)
  let a := primitiveDensity p
  let W := rootWeight p
  have hWp : 1 ≤ W := rootWeight_ge_one p
  have hx : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < p by omega)
  have hx₀ : 0 ≤ x := by positivity
  obtain ⟨hd₁,hd₂⟩ := hd hpF.out
  obtain ⟨L,R,hL,hLa,hmass,he,hm,hC⟩ := hb a W hd₁ hWp hd₂
  let E₂ := 3*K*x^(1/2:ℝ)*W^3
  let E := K*L*x^(1/2:ℝ)*W^L
  let H := K*x^(1/2:ℝ)
  let C : ℕ := ⌊x^ε⌋₊
  have hEL : ∀ r s : ℕ, r ≤ s →
      K*r*x^(1/2:ℝ)*W^r ≤ K*s*x^(1/2:ℝ)*W^s := by
    intro r s hrs
    have hh : (r:ℝ) ≤ s := by exact_mod_cast hrs
    have hm := pow_le_pow_right₀ hWp hrs
    have hrw := mul_le_mul hh hm (by positivity : 0 ≤ W^r) (by positivity : (0:ℝ) ≤ s)
    have h := mul_le_mul_of_nonneg_left hrw (show 0 ≤ K*x^(1/2:ℝ) by positivity)
    linarith only [h]
  have h₂E : E₂ ≤ E := by
    have h := hEL 3 L (by omega)
    dsimp [E₂,E]
    norm_num at h
    linarith only [h]
  have hbud : Budget p L R C E₂ E H :=
    budget_of_simple p (by omega) hL hLa (by dsimp [E]; positivity) (by dsimp [H]; positivity)
      h₂E hmass he hm hC
  have h₂ (T : Finset (ZMod p)) (ht : T.card ≤ 3) :
      |((shiftAll (primitives p) T).card:ℝ)-x*a^T.card| ≤ E₂ := by
    have h := hEL T.card 3 ht
    have hh := (hW T).1.trans h
    dsimp [E₂]
    norm_num at hh
    linarith only [hh]
  have hE (T : Finset (ZMod p)) (ht : T.card ≤ L) :
      |((shiftAll (primitives p) T).card:ℝ)-x*a^T.card| ≤ E :=
    (hW T).1.trans (hEL T.card L ht)
  have hN (T : Finset (ZMod p)) :
      ((shiftAll (nonresidues p) T).card:ℝ) ≤ x*(1/2)^T.card+H*T.card := (hW T).2
  have hc₂ : 2 ≤ C := (Nat.le_floor_iff (Real.rpow_nonneg hx₀ _)).mpr (by simpa [x] using hCg)
  obtain ⟨hEx,hOpt⟩ := finite_optimum_within p (by omega) hc₂ hbud h₂ hE (fun T _ => hN T)
  refine ⟨hEx,fun A B h => ⟨(hOpt A B h).1,?_⟩⟩
  have h' := (hOpt A B h).2
  dsimp only [E₂,x,W] at h'
  linarith only [h']


#print axioms largest_primitive_sumset_within
end OSP.Paley
