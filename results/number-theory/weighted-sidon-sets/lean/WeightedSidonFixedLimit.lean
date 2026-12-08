import WeightedSidonSpatialTail
import WeightedSidonBinomial
open Finset BigOperators Filter Topology
namespace OSP.WeightedSidon

def EventuallyLimit (f : ℕ→ℝ) (y : ℝ) : Prop :=
  ∀ eps : ℝ, 0<eps → ∃ N : ℕ, ∀ n≥N, |f n-y|≤eps

lemma eventuallyLimit_iff_tendsto (f : ℕ→ℝ) (y : ℝ) :
    EventuallyLimit f y ↔ Tendsto f atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h eps he
    obtain ⟨N,hN⟩ := h (eps/2) (by linarith)
    exact ⟨N,fun n hn => by rw [Real.dist_eq]; exact (hN n hn).trans_lt (by linarith)⟩
  · intro h eps he
    obtain ⟨N,hN⟩ := h eps he
    exact ⟨N,fun n hn => by simpa only [Real.dist_eq] using (hN n hn).le⟩

lemma sqrt_nat_tendsto_top : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt (b^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : b^2≤n := hN.le.trans (by exact_mod_cast hn)
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  have hp := Real.sqrt_nonneg (n:ℝ)
  nlinarith

noncomputable def primeChoices (a n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun q => Nat.Prime q ∧ a*q^2≤n

noncomputable def chosenPrime (a n : ℕ) : ℕ := by
  classical
  exact if h : (primeChoices a n).Nonempty then (primeChoices a n).max' h else 0

lemma chosenPrime_bounds {a n q : ℕ} (hq : q∈primeChoices a n) :
    chosenPrime a n∈primeChoices a n ∧ q≤chosenPrime a n := by
  classical
  have h : (primeChoices a n).Nonempty := ⟨q,hq⟩
  rw [chosenPrime,dif_pos h]
  exact ⟨max'_mem _ _,le_max' _ _ hq⟩

theorem chosenPrime_limit (pnt : PrimeNearBelow) (a : ℕ) (ha : 0<a) :
    EventuallyLimit (fun n => ((chosenPrime a n-1:ℕ):ℝ)/Real.sqrt n) (1/Real.sqrt a) ∧
    ∃ N : ℕ, ∀ n≥N, chosenPrime a n∈primeChoices a n := by
  have hA : (0:ℝ)<a := by exact_mod_cast ha
  have hAS : 0<Real.sqrt (a:ℝ) := by positivity
  have hs (eta : ℝ) (he : 0<eta) (he1 : eta<1) :
      ∃ N : ℕ, ∀ n≥N, chosenPrime a n∈primeChoices a n ∧
        (1-eta)*Real.sqrt n/Real.sqrt a≤((chosenPrime a n-1:ℕ):ℝ) ∧
        ((chosenPrime a n-1:ℕ):ℝ)≤Real.sqrt n/Real.sqrt a := by
    obtain ⟨X,hX⟩ := pnt (eta/2) (by linarith) (by linarith)
    let Y := max X (2/eta)
    have hY : 0<Y := lt_of_lt_of_le (div_pos (by norm_num) he) (le_max_right ..)
    obtain ⟨M,hM⟩ := exists_nat_gt ((a:ℝ)*Y^2)
    refine ⟨max 1 M,?_⟩
    intro n hn
    have hn1 : (1:ℝ)≤n := by exact_mod_cast ((le_max_left 1 M).trans hn)
    have hnM : (M:ℝ)≤n := by exact_mod_cast ((le_max_right 1 M).trans hn)
    let s := Real.sqrt (n/(a:ℝ))
    have hs0 : 0≤s := Real.sqrt_nonneg _
    have hs2 : s^2=(n:ℝ)/a := Real.sq_sqrt (by positivity)
    have hsy : Y≤s := by
      have hys : Y^2≤s^2 := by rw [hs2,le_div_iff₀ hA]; nlinarith [hM.le.trans hnM]
      nlinarith
    obtain ⟨q,hp,hlo,hhi⟩ := hX s ((le_max_left ..).trans hsy)
    have hq0 : 0<q := hp.pos
    have hq2 : (q:ℝ)^2≤s^2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 2
    have hqn : (a:ℝ)*(q:ℝ)^2≤n := by
      rw [hs2,le_div_iff₀ hA] at hq2
      simpa [mul_comm] using hq2
    have hqN : q≤n := by
      have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
      have hq1 : (1:ℝ)≤q := by exact_mod_cast hq0
      have hqa := mul_le_mul_of_nonneg_right ha1 (sq_nonneg (q:ℝ))
      have hqq := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg q : (0:ℝ)≤q)
      have h : (q:ℝ)≤n := by nlinarith
      exact_mod_cast h
    have hqc : q∈primeChoices a n := by
      unfold primeChoices
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,by exact_mod_cast hqn⟩
    obtain ⟨hc,hcQ⟩ := chosenPrime_bounds hqc
    let Q := chosenPrime a n
    have hQ : Nat.Prime Q ∧ a*Q^2≤n := (mem_filter.mp hc).2
    have hQr : (Q:ℝ)-1=((Q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub hQ.1.pos,Nat.cast_one]
    have hle : (q:ℝ)≤Q := by exact_mod_cast hcQ
    have he2 : 1≤eta*s/2 := by
      have hp := (le_max_right X (2/eta)).trans hsy
      rw [div_le_iff₀ he] at hp
      nlinarith
    have hlow : (1-eta)*s≤((Q-1:ℕ):ℝ) := by rw [←hQr]; nlinarith only [hlo,hle,he2]
    have hQ2 : (Q:ℝ)^2≤s^2 := by
      rw [hs2,le_div_iff₀ hA]
      have he : (a:ℝ)*(Q:ℝ)^2≤n := by exact_mod_cast hQ.2
      simpa [mul_comm] using he
    have hhigh : ((Q-1:ℕ):ℝ)≤s := by
      rw [←hQr]
      have hp : (0:ℝ)≤Q := Nat.cast_nonneg Q
      nlinarith
    have hse : s=Real.sqrt n/Real.sqrt a := Real.sqrt_div (Nat.cast_nonneg n) _
    rw [hse,←mul_div_assoc] at hlow
    rw [hse] at hhigh
    exact ⟨hc,hlow,hhigh⟩
  constructor
  · intro eps he
    let eta := min (1/2) (eps*Real.sqrt a)
    have hη : 0<eta := lt_min (by norm_num) (by positivity)
    have hη1 : eta<1 := (min_le_left ..).trans_lt (by norm_num)
    obtain ⟨N,hN⟩ := hs eta hη hη1
    refine ⟨max 1 N,?_⟩
    intro n hn
    have hN' := (le_max_right 1 N).trans hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left (1:ℕ) N).trans hn))
    have hsn : 0<Real.sqrt (n:ℝ) := by positivity
    obtain ⟨_,hl,hh⟩ := hN n hN'
    apply abs_le.mpr
    have hl' : (1-eta)/Real.sqrt a≤((chosenPrime a n-1:ℕ):ℝ)/Real.sqrt n := by
      apply (le_div_iff₀ hsn).mpr
      rw [show (1-eta)/Real.sqrt (a:ℝ)*Real.sqrt n = (1-eta)*Real.sqrt n/Real.sqrt a by ring]
      exact hl
    have hh' : ((chosenPrime a n-1:ℕ):ℝ)/Real.sqrt n≤1/Real.sqrt a := by
      apply (div_le_iff₀ hsn).mpr
      rw [show 1/Real.sqrt (a:ℝ)*Real.sqrt n = Real.sqrt n/Real.sqrt a by ring]
      exact hh
    have hηe : eta/Real.sqrt a≤eps := (div_le_iff₀ hAS).mpr (min_le_right ..)
    have hsplit : (1-eta)/Real.sqrt a=1/Real.sqrt a-eta/Real.sqrt a := by ring
    rw [hsplit] at hl'
    constructor <;> linarith
  · obtain ⟨N,hN⟩ := hs (1/2) (by norm_num) (by norm_num)
    exact ⟨N,fun n hn => (hN n hn).1⟩

#print axioms chosenPrime_limit

noncomputable def chosenSeed (seed : RuzsaModularSeeds) (q : ℕ) : Finset ℕ := by
  classical
  exact if h : Nat.Prime q then Classical.choose (seed q h) else ∅

lemma chosenSeed_spec (seed : RuzsaModularSeeds) (q : ℕ) (hq : Nat.Prime q) :
    (chosenSeed seed q).card=q-1 ∧
      (∀ r∈chosenSeed seed q, r<q*(q-1)) ∧ ModularSidon (q*(q-1)) (chosenSeed seed q) := by
  rw [chosenSeed,dif_pos hq]
  exact Classical.choose_spec (seed q hq)


lemma sizeSlice_mass_lower (n k : ℕ) {c : ℝ} (hc : 0<c) :
    ((sidonOfSize n k).card:ℝ)*c^k≤partition n (fun _ => c) := by
  classical
  let v (A : Finset ℕ) := ∏ _x∈A,c
  have h := sum_le_sum_of_subset_of_nonneg (f:=v)
      (filter_subset (fun A : Finset ℕ => A.card=k) (sidonFamily n))
      (fun A _ _ => Finset.prod_nonneg (fun _ _ => hc.le))
  change (∑ A∈sidonOfSize n k,v A)≤partition n _ at h
  have hh (A : Finset ℕ) (hA : A∈sidonOfSize n k) : v A=c^k := by
    dsimp [v]
    rw [prod_const,(mem_filter.mp hA).2]
  exact (by
    calc
      _ = ∑ _A∈sidonOfSize n k,c^k := by simp [nsmul_eq_mul]
      _ = ∑ A∈sidonOfSize n k,v A := (sum_congr rfl hh).symm
      _ ≤ _ := h)

lemma entropy_activity_identity {a : ℕ} {c : ℝ} (ha : 0<a) (hc : 0<c) :
    let ρ := typicalCoeff c a
    binaryEntropy (ρ*Real.sqrt a)/Real.sqrt a+ρ*Real.log a =
      widthScore a c-ρ*Real.log c := by
  dsimp only
  let A := (a:ℝ)
  let v := Real.sqrt A
  let D := 1+A*c
  let ρ := typicalCoeff c a
  have hA : 0<A := by dsimp [A]; exact_mod_cast ha
  have hv : 0<v := Real.sqrt_pos.2 hA
  have hv2 : v^2=A := Real.sq_sqrt hA.le
  have hD : 0<D := by dsimp [D]; positivity
  have hρ : ρ=c*v/D := rfl
  have he : ρ*v=A*c/D := by
    rw [hρ]
    field_simp
    exact hv2
  have he' : 1-ρ*v=1/D := by
    rw [he]
    field_simp
    dsimp [D]
    ring
  have hlog : Real.log (ρ*v)=Real.log A+Real.log c-Real.log D := by
    rw [he,Real.log_div (mul_pos hA hc).ne' hD.ne',Real.log_mul hA.ne' hc.ne']
  have hlog' : Real.log (1-ρ*v)= -Real.log D := by rw [he',one_div,Real.log_inv]
  change binaryEntropy (ρ*v)/v+ρ*Real.log A=Real.log D/v-ρ*Real.log c
  unfold binaryEntropy
  rw [hlog,hlog']
  field_simp
  ring

#print axioms entropy_activity_identity

lemma typical_fraction_interior {a : ℕ} {c : ℝ} (ha : 0<a) (hc : 0<c) :
    0<typicalCoeff c a*Real.sqrt a ∧ typicalCoeff c a*Real.sqrt a<1 := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hs : 0<Real.sqrt (a:ℝ) := by positivity
  have hD : 0<1+(a:ℝ)*c := by positivity
  constructor
  · unfold typicalCoeff
    positivity
  · unfold typicalCoeff
    rw [div_mul_eq_mul_div,div_lt_one hD]
    rw [show c*Real.sqrt (a:ℝ)*Real.sqrt (a:ℝ)=c*(Real.sqrt (a:ℝ))^2 by ring,
      Real.sq_sqrt ha'.le]
    nlinarith

theorem weighted_sidon_fixed_size (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (k : ℕ→ℕ)
    (hk : Tendsto (fun n => (k n:ℝ)/Real.sqrt n) atTop (𝓝 (typicalCoeff c a))) :
    Tendsto (fun n => Real.log ((sidonOfSize n (k n)).card:ℝ)/Real.sqrt n) atTop
      (𝓝 (binaryEntropy (typicalCoeff c a * Real.sqrt a)/Real.sqrt a + typicalCoeff c a*Real.log a)) := by
  classical
  have ha := hmax.1
  let v := Real.sqrt (a:ℝ)
  have hv : 0<v := Real.sqrt_pos.2 (by exact_mod_cast ha)
  let ρ := typicalCoeff c a
  let p := ρ*v
  let q (n : ℕ) := chosenPrime a n
  let m (n : ℕ) := q n-1
  obtain ⟨hm,hq⟩ := chosenPrime_limit pnt a ha
  have hmR : Tendsto (fun n => (m n:ℝ)/Real.sqrt n) atTop (𝓝 (1/v)) :=
    (eventuallyLimit_iff_tendsto _ _).mp hm
  have hmTop : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have h1 : (1/(2*v):ℝ)<1/v := by
      have h := div_lt_div_of_pos_left (show 0<(1:ℝ) by norm_num) hv (show v<2*v by linarith)
      exact h
    filter_upwards [hmR.eventually_const_lt h1,
      (sqrt_nat_tendsto_top.eventually (eventually_ge_atTop ((2*v)*(b:ℝ)))),
      eventually_ge_atTop (1:ℕ)] with n hn1 hn2 hn3
    have hn0 : (0:ℝ)<n := by exact_mod_cast hn3
    have hsn : 0<Real.sqrt (n:ℝ) := by positivity
    have h := (lt_div_iff₀ hsn).mp hn1
    have hh := mul_le_mul_of_nonneg_left hn2 (show 0<1/(2*v) by positivity).le
    have hR : (1/(2*v):ℝ)*(2*v*(b:ℝ))=b := by field_simp
    rw [hR] at hh
    exact_mod_cast hh.trans h.le
  have hp0 : 0<p := (typical_fraction_interior ha hc).1
  have hp1 : p<1 := (typical_fraction_interior ha hc).2
  have hkRatio : Tendsto (fun n => (k n:ℝ)/m n) atTop (𝓝 p) := by
    have h := hk.div hmR (by positivity : (1/v:ℝ)≠0)
    have hP : ρ/(1/v)=p := by dsimp [p]; field_simp
    rw [hP] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),hmTop.eventually (eventually_ge_atTop (1:ℕ))] with n hn hmn
    have hsn : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hmN : (0:ℝ)<m n := by exact_mod_cast hmn
    change (((k n:ℝ)/Real.sqrt n)/((m n:ℝ)/Real.sqrt n))=(k n:ℝ)/m n
    field_simp
  have hkLe : ∀ᶠ n in atTop, k n≤m n := by
    filter_upwards [hkRatio.eventually_lt_const hp1,hmTop.eventually (eventually_ge_atTop (1:ℕ))] with n hn hm
    have hm' : (0:ℝ)<m n := by exact_mod_cast hm
    have hz := (div_lt_one hm').mp hn
    exact_mod_cast hz.le
  have hEnt := binomial_entropy_limit m k p hp0 hp1 hmTop hkLe hkRatio
  let L (n : ℕ) := (Real.log ((m n).choose (k n):ℝ)/m n)*((m n:ℝ)/Real.sqrt n)
                    + ((k n:ℝ)/Real.sqrt n)*Real.log a
  let U (n : ℕ) := logPressure n c - ((k n:ℝ)/Real.sqrt n)*Real.log c
  have hL : Tendsto L atTop (𝓝 (binaryEntropy p/v+ρ*Real.log a)) := by
    have h := (hEnt.mul hmR).add (hk.mul_const (Real.log a))
    simpa [L,div_eq_mul_inv] using h
  have hlog : Tendsto (fun n => logPressure n c) atTop (𝓝 C) :=
    (eventuallyLimit_iff_tendsto _ _).mp (logPressure_converges_for_max seed pnt Y hc hmax)
  have hU : Tendsto U atTop (𝓝 (binaryEntropy p/v+ρ*Real.log a)) := by
    have h := hlog.sub (hk.mul_const (Real.log c))
    have hh := entropy_activity_identity ha hc
    dsimp only at hh
    rw [←hmax.2.1] at hh
    change binaryEntropy p/v+ρ*Real.log a=C-ρ*Real.log c at hh
    rwa [←hh] at h
  have hgood : ∀ᶠ n in atTop, q n∈primeChoices a n := by
    obtain ⟨N,hN⟩ := hq
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN n hn
  have hfinite : ∀ᶠ n in atTop, (m n).choose (k n)*a^(k n) ≤ (sidonOfSize n (k n)).card := by
    filter_upwards [hgood,hkLe] with n hn hk
    have hq' : Nat.Prime (q n) ∧ a*(q n)^2≤n := (mem_filter.mp hn).2
    let B := chosenSeed seed (q n)
    obtain ⟨hb,hB,hMo⟩ := chosenSeed_spec seed (q n) hq'.1
    have hQ : 0<q n*(q n-1) := Nat.mul_pos hq'.1.pos (by have h := hq'.1.two_le; omega)
    have hQA : a*(q n*(q n-1))≤n := by
      have h := Nat.mul_le_mul_left (q n) (Nat.sub_le (q n) 1)
      exact (Nat.mul_le_mul_left a h).trans (by simpa [pow_two] using hq'.2)
    have hh := sidon_fixed_size_lower B hQ hB hMo hQA (k:=k n)
    change B.card=m n at hb
    rw [hb] at hh
    exact hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [hfinite,hkLe,hmTop.eventually (eventually_ge_atTop (1:ℕ)),eventually_ge_atTop (1:ℕ)] with n h1 h2 hmn hn
    have hsn : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hmN : (0:ℝ)<m n := by exact_mod_cast hmn
    have hCh : (0:ℝ)<(m n).choose (k n) := by exact_mod_cast Nat.choose_pos h2
    have ha' : (0:ℝ)<a := by exact_mod_cast ha
    have hz : ((m n).choose (k n):ℝ)*(a:ℝ)^(k n)≤(sidonOfSize n (k n)).card := by exact_mod_cast h1
    have hlog := Real.log_le_log (mul_pos hCh (pow_pos ha' _)) hz
    rw [Real.log_mul hCh.ne' (pow_pos ha' _).ne',Real.log_pow] at hlog
    unfold L
    apply (le_div_iff₀ hsn).mpr
    have h0 : (m n:ℝ)≠0 := hmN.ne'
    have hEq : ((Real.log ((m n).choose (k n):ℝ)/m n)*((m n:ℝ)/Real.sqrt n)
        + ((k n:ℝ)/Real.sqrt n)*Real.log a)*Real.sqrt n =
          Real.log ((m n).choose (k n):ℝ)+(k n:ℝ)*Real.log a := by field_simp
    rwa [hEq]
  · filter_upwards [hfinite,hkLe,eventually_ge_atTop (1:ℕ)] with n hf hh hn
    have hsn : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hcnt : (0:ℝ)<(sidonOfSize n (k n)).card := by
      have h := Nat.mul_pos (Nat.choose_pos hh) (pow_pos ha (k n))
      exact_mod_cast h.trans_le hf
    have hp := sizeSlice_mass_lower n (k n) hc
    have hlog := Real.log_le_log (mul_pos hcnt (pow_pos hc _)) hp
    rw [Real.log_mul hcnt.ne' (pow_pos hc _).ne',Real.log_pow] at hlog
    unfold U logPressure
    have hz := div_le_div_of_nonneg_right hlog hsn.le
    rw [add_div] at hz
    calc
      _≤ Real.log (partition n (fun _ => c))/Real.sqrt n-(k n:ℝ)*Real.log c/Real.sqrt n :=
        le_sub_iff_add_le.mpr hz
      _ = _ := by ring

#print axioms weighted_sidon_fixed_size

lemma weighted_event_mono (n : ℕ) {c : ℝ} (hc : 0<c) {B D : Finset ℕ→Prop}
    (h : ∀ A∈sidonFamily n, B A → D A) :
    weightedEvent n c B≤weightedEvent n c D := by
  classical
  unfold weightedEvent
  apply div_le_div_of_nonneg_right _ (partition_pos n _ (fun _ => hc.le)).le
  apply sum_le_sum_of_subset_of_nonneg _ (fun A _ _ => by positivity)
  intro A hA
  simp only [mem_filter] at *
  exact ⟨hA.1,h A hA.1 hA.2⟩

lemma size_event_mass (n k : ℕ) (c : ℝ) :
    weightedEvent n c (fun A => A.card=k)=
      (sidonOfSize n k).card*c^k/partition n (fun _ => c) := by
  classical
  unfold weightedEvent
  congr 1
  let S := sidonOfSize n k
  have h (A : Finset ℕ) (hA : A∈S) : c^A.card=c^k := by
    have hh : A.card=k := (mem_filter.mp hA).2
    rw [hh]
  have hS' : @Finset.filter _ (fun A : Finset ℕ => A.card=k)
      (fun _ => Classical.propDecidable _) (sidonFamily n)=S := by
    ext A
    simp [S,sidonOfSize]
  rw [hS']
  rw [sum_congr (rfl : S=S) h,sum_const,nsmul_eq_mul]

lemma count_bound_logSlice_pos {a : ℕ} {c : ℝ} (ha : 0<a) (hc : 0<c) :
    0<binaryEntropy (typicalCoeff c a * Real.sqrt a)/Real.sqrt a + typicalCoeff c a*Real.log a := by
  have h1 := typical_fraction_interior ha hc
  let p := typicalCoeff c a * Real.sqrt a
  have hlog : Real.log p<0 := Real.log_neg h1.1 h1.2
  have hlog' : Real.log (1-p)<0 := Real.log_neg (sub_pos.mpr h1.2) (by have h := h1.1; change 0<p at h; linarith)
  have hp0 : 0<p := h1.1
  have hp1 : 0<1-p := sub_pos.mpr h1.2
  have hh : 0<binaryEntropy p := by
    unfold binaryEntropy
    have h := mul_neg_of_pos_of_neg hp0 hlog
    have h' := mul_neg_of_pos_of_neg hp1 hlog'
    linarith
  have hs : (0:ℝ)<Real.sqrt a := Real.sqrt_pos.2 (by exact_mod_cast ha)
  have ht : 0≤typicalCoeff c a := by unfold typicalCoeff; positivity
  have hL : (1:ℝ)≤a := by exact_mod_cast ha
  exact add_pos_of_pos_of_nonneg (div_pos hh hs) (mul_nonneg ht (Real.log_nonneg hL))

theorem fixed_size_event_exponential_rate (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (k : ℕ→ℕ)
    (hk : Tendsto (fun n => (k n:ℝ)/Real.sqrt n) atTop (𝓝 (typicalCoeff c a))) :
    (∀ᶠ n in atTop, 0<(sidonOfSize n (k n)).card) ∧
    Tendsto (fun n => Real.log (weightedEvent n c (fun A => A.card=k n))/Real.sqrt n) atTop (𝓝 0) := by
  let ρ := typicalCoeff c a
  let R := binaryEntropy (ρ*Real.sqrt a)/Real.sqrt a+ρ*Real.log a
  have hSize := weighted_sidon_fixed_size seed pnt Y hc hmax k hk
  have hR : 0<R := count_bound_logSlice_pos hmax.1 hc
  have hCount : ∀ᶠ n in atTop, 0<(sidonOfSize n (k n)).card := by
    filter_upwards [hSize.eventually_const_lt hR] with n hn
    by_contra! h0
    have hz : (sidonOfSize n (k n)).card=0 := by omega
    rw [hz,Nat.cast_zero,Real.log_zero,zero_div] at hn
    exact lt_irrefl (0:ℝ) hn
  refine ⟨hCount,?_⟩
  have hPr := (eventuallyLimit_iff_tendsto _ _).mp (logPressure_converges_for_max seed pnt Y hc hmax)
  have ht := (hSize.add (hk.mul_const (Real.log c))).sub hPr
  have h_r : R+ρ*Real.log c-C=0 := by
    have he := entropy_activity_identity hmax.1 hc
    dsimp only at he
    rw [←hmax.2.1] at he
    change R=C-ρ*Real.log c at he
    linarith
  rw [h_r] at ht
  apply ht.congr'
  filter_upwards [hCount] with n hn
  have hCnt : (0:ℝ)<(sidonOfSize n (k n)).card := by exact_mod_cast hn
  have hP := partition_pos n (fun _ => c) (fun _ => hc.le)
  change _ = Real.log (weightedEvent n c (fun A => A.card=k n))/Real.sqrt n
  rw [size_event_mass,Real.log_div (mul_pos hCnt (pow_pos hc _)).ne' hP.ne',
    Real.log_mul hCnt.ne' (pow_pos hc _).ne',Real.log_pow]
  unfold logPressure
  ring

theorem fixed_size_event_lower_exp (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (k : ℕ→ℕ)
    (hk : Tendsto (fun n => (k n:ℝ)/Real.sqrt n) atTop (𝓝 (typicalCoeff c a))) :
    ∀ eta : ℝ, 0<eta → ∃ N : ℕ, ∀ n≥N,
      0<(sidonOfSize n (k n)).card ∧
      Real.exp (-eta*Real.sqrt n)≤weightedEvent n c (fun A => A.card=k n) := by
  intro eta he
  obtain ⟨hCount,ht⟩ := fixed_size_event_exponential_rate seed pnt Y hc hmax k hk
  have hη : -eta<0 := neg_lt_zero.mpr he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ht.eventually_const_lt hη).and hCount)
  refine ⟨max 1 N,?_⟩
  intro n hn
  have hn' := (le_max_right 1 N).trans hn
  obtain ⟨hlo,hp⟩ := hN n hn'
  refine ⟨hp,?_⟩
  have hv : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left (1:ℕ) N).trans hn)))
  have h := (lt_div_iff₀ hv).mp hlo
  have hPos : 0<weightedEvent n c (fun A => A.card=k n) := by
    rw [size_event_mass]
    have hz : (0:ℝ)<(sidonOfSize n (k n)).card := by exact_mod_cast hp
    exact div_pos (mul_pos hz (pow_pos hc _)) (partition_pos n _ (fun _ => hc.le))
  simpa only [Real.exp_log hPos] using (Real.exp_le_exp.mpr h.le)

noncomputable def conditionalSizeEvent (n k : ℕ) (B : Finset ℕ→Prop) : ℝ := by
  classical
  exact (((sidonOfSize n k).filter B).card:ℝ)/(sidonOfSize n k).card

lemma conditional_size_ratio (n k : ℕ) {c : ℝ} (hc : 0<c) (B : Finset ℕ→Prop) :
    conditionalSizeEvent n k B =
      weightedEvent n c (fun A => A.card=k ∧ B A)/weightedEvent n c (fun A => A.card=k) := by
  classical
  unfold conditionalSizeEvent
  rw [size_event_mass]
  let F := (sidonOfSize n k).filter B
  have hF : @Finset.filter _ (fun A : Finset ℕ => A.card=k ∧ B A)
      (fun _ => Classical.propDecidable _) (sidonFamily n)=F := by
    ext A
    simp [F,sidonOfSize,and_assoc]
  have hh : weightedEvent n c (fun A => A.card=k ∧ B A) =
       (F.card:ℝ)*c^k/partition n (fun _ => c) := by
    unfold weightedEvent
    rw [hF]
    congr 1
    have h (A : Finset ℕ) (hA : A∈F) : c^A.card=c^k := by
      have hz : A.card=k := (mem_filter.mp (mem_filter.mp hA).1).2
      rw [hz]
    rw [sum_congr (rfl : F=F) h,sum_const,nsmul_eq_mul]
  rw [hh]
  let P := partition n (fun _ => c)
  have hP : 0<P := partition_pos n _ (fun _ => hc.le)
  have hn : c^k≠0 := (pow_pos hc _).ne'
  change (F.card:ℝ)/(sidonOfSize n k).card =
    ((F.card:ℝ)*c^k/P)/(((sidonOfSize n k).card:ℝ)*c^k/P)
  by_cases he : ((sidonOfSize n k).card:ℝ)=0
  · simp [he]
  · field_simp

theorem weighted_sidon_conditioned_profile (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangSpatialInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (hun : ∀ b : ℕ, 0<b → b≠a → widthScore b c<C)
    (k : ℕ→ℕ) (hk : Tendsto (fun n => (k n:ℝ)/Real.sqrt n) atTop (𝓝 (typicalCoeff c a))) :
    ∀ eps : ℝ, 0<eps → ∃ d : ℝ, 0<d ∧ ∃ N : ℕ, ∀ n≥N,
      conditionalSizeEvent n (k n) (BadInterval n (typicalCoeff c a) eps)≤Real.exp (-d*Real.sqrt n) := by
  intro eps he
  obtain ⟨d,hd,N₁,h₁⟩ := weighted_sidon_spatial_profile seed pnt Y hc hmax hun eps he
  obtain ⟨N₂,h₂⟩ := fixed_size_event_lower_exp seed pnt (spatial_yang_hom Y)
    hc hmax k hk (d/2) (by positivity)
  refine ⟨d/2,by positivity,max N₁ N₂,?_⟩
  intro n hn
  have h1 := h₁ n ((le_max_left ..).trans hn)
  have h2 := (h₂ n ((le_max_right ..).trans hn)).2
  rw [conditional_size_ratio n (k n) hc]
  have hz : weightedEvent n c (fun A => A.card=k n ∧ BadInterval n (typicalCoeff c a) eps A)≤
      Real.exp (-d*Real.sqrt n) :=
    (weighted_event_mono n hc (fun _ _ h => h.2)).trans h1
  apply (div_le_iff₀ ((Real.exp_pos _).trans_le h2)).mpr
  exact hz.trans (calc
    _ = Real.exp (-(d/2)*Real.sqrt n)*Real.exp (-(d/2)*Real.sqrt n) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

#print axioms fixed_size_event_lower_exp
#print axioms weighted_sidon_conditioned_profile
end OSP.WeightedSidon
