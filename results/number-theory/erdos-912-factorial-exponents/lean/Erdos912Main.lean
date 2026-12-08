import Erdos912Moments
import Erdos912Poisson

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section
open Classical

def primeCountReal (x : ℝ) : ℝ := (primes ⌊x⌋₊).card

/-- The ordinary prime number theorem pi(x) ~ x/log x, with inclusive pi. -/
def PrimeNumberTheorem912 : Prop :=
  Tendsto (fun x : ℝ => primeCountReal x/(x/Real.log x)) atTop (𝓝 1)

def centralBins (a b : ℝ) (n : ℕ) : Finset ℕ := (primeWindow a b n).image (binOf n)

theorem centralBins_eq_filter (a b : ℝ) (n : ℕ) :
    centralBins a b n = (Finset.range (n+1)).filter (fun k => 0 < (primeWindowBin a b n k).card) := by
  ext k
  simp only [centralBins,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.card_pos,
    Finset.Nonempty,primeWindowBin,binOf]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_self _ _),p,hp,rfl⟩
  · rintro ⟨_,p,hp,rfl⟩
    exact ⟨p,hp,rfl⟩

theorem central_tail_card (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (n : ℕ) (hX : 0 < xa n)
    (hL : 0 < la n) (hEq : xa n ^2 = (n:ℝ)*la n) :
    0 ≤ ((occupiedBins n).card:ℝ)-(centralBins a b n).card ∧
    ((occupiedBins n).card:ℝ)-(centralBins a b n).card ≤ primeCountReal (a*xa n)+(xa n/la n)/b := by
  let s := centralBins a b n
  let T := occupiedBins n
  let A := (primes ⌊a*xa n⌋₊).image (binOf n)
  let B := Finset.Icc 1 ⌊(xa n/la n)/b⌋₊
  have hsub : s ⊆ T := by
    apply Finset.image_subset_image
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1,hp'.2.1⟩
  have hU : T ⊆ s ∪ (A ∪ B) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have ⟨hpN,hpp⟩ := mem_primes.mp hp
    by_cases hlo : (p:ℝ)/xa n < a
    · have hpF : p ≤ ⌊a*xa n⌋₊ := Nat.le_floor ((div_lt_iff₀ hX).1 hlo).le
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,mem_primes.mpr ⟨hpF,hpp⟩,rfl⟩))
    by_cases hhi : (p:ℝ)/xa n < b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpN),hpp,le_of_not_gt hlo,hhi⟩,rfl⟩)
    · have hbb : 0 < b := ha.trans_le hab
      have hpx := (le_div_iff₀ hX).1 (le_of_not_gt hhi)
      have hpp' : (0:ℝ)<p := by exact_mod_cast hpp.pos
      have he : (n:ℝ)/(b*xa n) = (xa n/la n)/b := by
        field_simp
        nlinarith only [hEq]
      have hbound : ((binOf n p:ℕ):ℝ) ≤ (xa n/la n)/b := by
        rw [← he]
        apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hbb hX) hpx).trans'
        apply (le_div_iff₀ hpp').2
        exact_mod_cast Nat.div_mul_le_self n p
      have hBB : binOf n p ∈ B := Finset.mem_Icc.mpr ⟨Nat.div_pos hpN hpp.pos,Nat.le_floor hbound⟩
      exact Finset.mem_union_right _ (Finset.mem_union_right _ hBB)
  have hcardB : (B.card:ℝ) ≤ (xa n/la n)/b := by
    have hh : B.card = ⌊(xa n/la n)/b⌋₊ := by simp [B,Nat.card_Icc]
    rw [hh]
    exact Nat.floor_le (div_nonneg (div_nonneg hX.le hL.le) (ha.le.trans hab))
  have hcardA : (A.card:ℝ) ≤ primeCountReal (a*xa n) := by unfold primeCountReal; exact_mod_cast (Finset.card_image_le : A.card ≤ (primes ⌊a*xa n⌋₊).card)
  have hh : (T.card:ℝ) ≤ (s.card:ℝ)+(A.card:ℝ)+(B.card:ℝ) := by
    have h := (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le A B
    exact_mod_cast (show T.card ≤ s.card+A.card+B.card by omega)
  have hle : (s.card:ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hsub
  exact ⟨sub_nonneg.mpr hle,by linarith only [hh,hcardB,hcardA]⟩

theorem scale_identity : ∀ᶠ n : ℕ in atTop, xa n/la n = factorialScale n := by
  filter_upwards [xa_eventually] with n hn
  have hL := zero_lt_one.trans_le hn.1
  symm
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hn.2.1.le hL.le)).mp
  change (Real.sqrt ((n:ℝ)/la n))^2=(xa n/la n)^2
  rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hL.le),div_pow,hn.2.2.1]
  field_simp

#print axioms central_tail_card
#print axioms scale_identity
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

theorem pnt_at_anchor (PNT : PrimeNumberTheorem912) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => primeCountReal (a*xa n)/(xa n/la n)) atTop (𝓝 (2*a)) := by
  have hX := xa_tends.const_mul_atTop ha
  have hP := PNT.comp hX
  have hS := (tendsto_inv_atTop_zero.comp la_tends).const_mul (Real.log a)
  have hD := log_xa_ratio.add hS
  simp only [mul_zero,add_zero] at hD
  have hR := (tendsto_const_nhds (x := a)).div hD (show (1/2:ℝ) ≠ 0 by norm_num)
  have hT := hP.mul hR
  rw [one_mul,show a/(1/2:ℝ)=2*a by ring] at hT
  apply hT.congr'
  filter_upwards [xa_eventually,xa_tends.eventually_ge_atTop (2/a)] with n hn hN
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  have hxa : 0 < a*xa n := mul_pos ha hn.2.1
  have hl : 0 < Real.log (a*xa n) := by
    apply Real.log_pos
    have h := (div_le_iff₀ ha).1 hN
    linarith only [h,show a*xa n=xa n*a by ring]
  dsimp only [Function.comp_apply,Pi.div_apply] 
  rw [← div_eq_mul_inv,← add_div,← Real.log_mul hn.2.1.ne' ha.ne',mul_comm (xa n) a]
  field_simp

theorem pnt_at_sqrt (PNT : PrimeNumberTheorem912) :
    Tendsto (fun n : ℕ => primeCountReal (Real.sqrt n)/(xa n/la n)) atTop (𝓝 0) := by
  have hX := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hP := PNT.comp hX
  have hD := (Real.tendsto_sqrt_atTop.comp la_tends)
  have hT := hP.mul ((tendsto_inv_atTop_zero.comp hD).const_mul (2:ℝ))
  simp only [mul_zero] at hT
  apply hT.congr'
  filter_upwards [xa_eventually,eventually_ge_atTop 3] with n hn hn3
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  have hla : Real.log (Real.sqrt n) = la n/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hn0]; unfold la; ring
  have hxa : xa n = Real.sqrt n*Real.sqrt (la n) := Real.sqrt_mul hn0.le _
  have hs₁ := Real.sqrt_pos.mpr hn0
  have hs₂ := Real.sqrt_pos.mpr hL
  dsimp only [Function.comp_apply]
  rw [hla,hxa]
  field_simp

theorem smallPrime_error (PNT : PrimeNumberTheorem912) :
    Tendsto (fun n : ℕ => ((smallPrimes n).card:ℝ)/(xa n/la n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (pnt_at_sqrt PNT)
  · filter_upwards [xa_eventually] with n hn
    exact div_nonneg (Nat.cast_nonneg _) (div_nonneg hn.2.1.le (zero_le_one.trans hn.1))
  · filter_upwards [xa_eventually] with n hn
    have sub : smallPrimes n ⊆ primes ⌊Real.sqrt n⌋₊ := by
      intro p hp
      have ⟨hp0,hpow⟩ := Finset.mem_filter.mp hp
      have hpow' : (p:ℝ)^2 ≤ n := by exact_mod_cast hpow
      exact mem_primes.mpr ⟨Nat.le_floor (Real.le_sqrt_of_sq_le hpow'),(mem_primes.mp hp0).2⟩
    apply div_le_div_of_nonneg_right _ (div_nonneg hn.2.1.le (zero_le_one.trans hn.1))
    unfold primeCountReal
    exact_mod_cast Finset.card_le_card sub

#print axioms pnt_at_anchor
#print axioms smallPrime_error
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Topology
noncomputable section

theorem normalized_scale_large : ∀ᶠ n : ℕ in atTop, 1 ≤ xa n/la n := by
  have ht := logpow_negligible 1 1 (by norm_num)
  simp only [Real.rpow_one] at ht
  filter_upwards [ht.eventually_le_const (show (0:ℝ)<1 by norm_num),xa_eventually] with n h hn
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  apply (le_div_iff₀ hL).2
  rw [one_mul]
  exact ((div_le_iff₀ hn.2.1).1 h).trans_eq (one_mul _)

theorem central_occupancy_limit
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (GM : GallagherMean)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n : ℕ => ((centralBins a b n).card:ℝ)/(xa n/la n))
      atTop (𝓝 (∫ x in a..b, density912 x)) := by
  let q := fun n => max 1 (xa n/la n)
  have hq (n : ℕ) : 0 < q n := zero_lt_one.trans_le (le_max_left _ _)
  have hQ : ∀ᶠ n : ℕ in atTop, q n = xa n/la n :=
    normalized_scale_large.mono fun n hn => max_eq_right hn
  have h := bonferroni912_limit
    (fun j n => (countMoment a b (j+1) n:ℝ)/q n)
    (fun n => ((centralBins a b n).card:ℝ)/q n)
    (fun j => 2^(j+1)*(profilePrimitive (j+1) b-profilePrimitive (j+1) a))
    (∫ x in a..b, density912 x) ?_ ?_ ?_
  · exact h.congr' (hQ.mono fun n hn => by dsimp only; rw [hn])
  · intro j
    exact (prime_bin_moment_limit HL ME VD KL ET GM (j+1) (by omega) a b ha hab).congr'
      (hQ.mono fun n hn => by
        change (countMoment a b (j+1) n:ℝ)/(xa n/la n) = (countMoment a b (j+1) n:ℝ)/q n
        rw [hn])
  · convert poissonTerm912_integral_hasSum a b ha hab.le using 1
    funext j
    rw [poissonTerm912_integral_closed]
    simp only [profilePrimitive,Nat.add_sub_cancel]
    ring
  · intro m n
    classical
    let s := Finset.range (n+1)
    let f := fun k => (primeWindowBin a b n k).card
    have hOcc : (∑ k ∈ s, occupied (f k)) = ((centralBins a b n).card:ℤ) := by
      rw [centralBins_eq_filter]
      simp only [occupied,Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [f]
      split <;> split <;> omega
    have hu := summed_bonferroni s f m
    rw [hOcc] at hu
    have hh (j : ℕ) : (∑ k ∈ s, ((f k).choose (j+1):ℤ)) = (countMoment a b (j+1) n:ℤ) := by simp [countMoment,s,f]
    simp only [hh] at hu
    have castSum (u : ℕ) : (((∑ j ∈ Finset.range u, (-1:ℤ)^j*(countMoment a b (j+1) n:ℤ)):ℤ):ℝ) =
        ∑ j ∈ Finset.range u, (-1:ℝ)^j*(countMoment a b (j+1) n:ℝ) := by push_cast; rfl
    have hcL := div_le_div_of_nonneg_right
      (show (((∑ j ∈ Finset.range (2*m), (-1:ℤ)^j*(countMoment a b (j+1) n:ℤ)):ℤ):ℝ) ≤ (centralBins a b n).card by exact_mod_cast hu.1) (hq n).le
    have hcU := div_le_div_of_nonneg_right
      (show ((centralBins a b n).card:ℝ) ≤ (((∑ j ∈ Finset.range (2*m+1), (-1:ℤ)^j*(countMoment a b (j+1) n:ℤ)):ℤ):ℝ) by exact_mod_cast hu.2) (hq n).le
    rw [castSum,Finset.sum_div] at hcL hcU
    simpa only [mul_div_assoc] using And.intro hcL hcU

theorem erdos912_factorial_exponents
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (GM : GallagherMean) (PNT : PrimeNumberTheorem912) :
    Tendsto (fun n : ℕ => (exponentCount n.factorial:ℝ)/factorialScale n)
      atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
  have hmain : Tendsto (fun n : ℕ => (exponentCount n.factorial:ℝ)/(xa n/la n))
      atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε/4 := by positivity
    have hG := (Metric.tendsto_nhds.1 truncatedGaussian912_tendsto (ε/4) hε')
    have hT : Tendsto (fun j : ℕ => 2*gaussLo912 j+1/gaussHi912 j) atTop (𝓝 0) := by
      have hi : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
      have h := tendsto_inv_atTop_zero.comp hi
      simpa [gaussLo912,gaussHi912,one_div,Function.comp_def] using (h.const_mul (2:ℝ)).add h
    obtain ⟨j,hjG,hjT,hj⟩ := (hG.and ((hT.eventually_lt tendsto_const_nhds hε').and (eventually_ge_atTop 1))).exists
    let a := gaussLo912 j
    let b := gaussHi912 j
    have ha : 0 < a := by dsimp [a,gaussLo912]; positivity
    have hb : 0 < b := by dsimp [b,gaussHi912]; positivity
    have hab : a < b := by
      have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
      dsimp only [a,b,gaussLo912,gaussHi912]
      exact (div_lt_iff₀ (show 0 < (j:ℝ)+1 by positivity)).2 (by nlinarith only [hjR,Nat.cast_nonneg (α := ℝ) j])
    have hC := Metric.tendsto_nhds.1 (central_occupancy_limit HL ME VD KL ET GM a b ha hab) (ε/4) hε'
    have hP := (pnt_at_anchor PNT a ha).eventually_lt tendsto_const_nhds (show 2*a < 2*a+ε/8 by linarith)
    have hS := (smallPrime_error PNT).eventually_lt tendsto_const_nhds (show 0<ε/8 by positivity)
    filter_upwards [hC,hP,hS,xa_eventually] with n hC hP hS hn
    let z := xa n/la n
    have hz : 0 < z := div_pos hn.2.1 (zero_lt_one.trans_le hn.1)
    have hd₁ := div_le_div_of_nonneg_right (cardinal_difference_bound n) hz.le
    rw [← show |z|=z from abs_of_pos hz,← abs_div,sub_div] at hd₁
    rw [abs_of_pos hz] at hd₁
    have hd₂ := central_tail_card a b ha hab.le n hn.2.1 (zero_lt_one.trans_le hn.1) hn.2.2.1
    have hd₂' := div_le_div_of_nonneg_right hd₂.2 hz.le
    change _ ≤ (primeCountReal (a*xa n)+z/b)/z at hd₂'
    rw [sub_div,add_div,div_right_comm z b z,div_self hz.ne'] at hd₂'
    have hdlo := div_nonneg hd₂.1 hz.le
    rw [sub_div] at hdlo
    rw [Real.dist_eq,abs_lt] at hC hjG ⊢
    rw [abs_le] at hd₁
    change 2*a+1/b < ε/4 at hjT
    change -(ε/4) < (∫ x in a..b, density912 x)-Real.sqrt (2*Real.pi) ∧
      (∫ x in a..b, density912 x)-Real.sqrt (2*Real.pi) < ε/4 at hjG
    dsimp only [z] at hd₁ hd₂' hdlo
    constructor <;> linarith only [hd₁.1,hd₁.2,hd₂',hdlo,hP,hS,hC.1,hC.2,hjG.1,hjG.2,hjT,hε]
  exact hmain.congr' (scale_identity.mono fun n hn => by rw [hn])

#print axioms erdos912_factorial_exponents
end
end OSP.Erdos912
