import WeightedSidonRealUpper
import Mathlib.Analysis.Real.Sqrt
open Finset BigOperators
namespace OSP.WeightedSidon
noncomputable def logPressure (n : ℕ) (c : ℝ) : ℝ :=
  Real.log (partition n (fun _ => c)) / Real.sqrt n

noncomputable def widthScore (a : ℕ) (c : ℝ) : ℝ :=
  Real.log (1+(a:ℝ)*c) / Real.sqrt a

noncomputable def partMass {n : ℕ} (S : RecordScheme n) (r : S.records) : ℝ :=
  ∑ P∈S.parts r, Real.sqrt P.card

lemma empty_sidon (n : ℕ) : (∅:Finset ℕ)∈sidonFamily n := by
  classical
  simp [sidonFamily,Sidon]

lemma partition_pos (n : ℕ) (w : ℕ→ℝ) (hw : ∀ x, 0≤w x) :
    0 < partition n w := by
  classical
  have ht := Finset.single_le_sum
    (f:=fun A : Finset ℕ => ∏ x∈A,w x)
    (fun A _ => prod_nonneg (fun x _ => hw x)) (empty_sidon n)
  change (∏ x∈(∅:Finset ℕ),w x)≤partition n w at ht
  simp only [prod_empty] at ht
  exact lt_of_lt_of_le zero_lt_one ht

lemma logWidthLower {M a n : ℕ} (B : Finset ℕ) (hM : 0<M)
    (hB : ∀ r∈B,r<M) (hS : ModularSidon M B) (han : a*M≤n)
    (c : ℝ) (hc : 0<c) :
    B.card*Real.log (1+(a:ℝ)*c) ≤ Real.log (partition n (fun _ => c)) := by
  have h1 : 0<(1+(a:ℝ)*c) := by positivity
  have h := Real.log_le_log (pow_pos h1 B.card) (partition_width_lower B hM hB hS han c hc.le)
  simpa only [Real.log_pow] using h

lemma homogeneous_log_upper {n : ℕ} (S : RecordScheme n) (c C d p m : ℝ)
    (hc : 0<c) (hp : 0≤p) (hm : 0≤m) (hC : 0≤C)
    (hscore : ∀ a : ℕ, 0<a → widthScore a c≤C)
    (hcard : (S.records.card:ℝ)≤Real.exp d)
    (hremoved : ∀ r, ((S.removed r).card:ℝ)≤m)
    (hmass : ∀ r, partMass S r≤p) :
    Real.log (partition n (fun _ => c)) ≤ d+m*Real.log (max 1 c)+C*p := by
  classical
  let L := Real.log (max 1 c)
  have hL : 0≤L := Real.log_nonneg (le_max_left _ _)
  have hRm (r : S.records) : (∏ _x∈S.removed r,c) ≤ Real.exp (m*L) := by
    have h1 : (∏ _x∈S.removed r,c) = c^(S.removed r).card := prod_const c
    rw [h1,←Real.exp_log (pow_pos hc _),Real.exp_le_exp,Real.log_pow]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hc (le_max_right _ _)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hremoved r) hL)
  have hProd (r : S.records) :
      (∏ P∈S.parts r,(1+∑ _x∈P,c)) ≤ Real.exp (C*p) := by
    have hP (P : Finset ℕ) : 0 < 1+∑ _x∈P,c := by
      have hh : 0≤∑ _x∈P,c := sum_nonneg (fun _ _ => hc.le)
      linarith
    have hv : 0 < (∏ P∈S.parts r,(1+∑ _x∈P,c)) := prod_pos (fun P _ => hP P)
    rw [←Real.exp_log hv,Real.exp_le_exp,Real.log_prod (fun P _ => (hP P).ne')]
    have hpart (P : Finset ℕ) (hPm : P∈S.parts r) :
        Real.log (1+∑ _x∈P,c) ≤ C*Real.sqrt P.card := by
      have hd := card_pos.mpr (S.parts_nonempty r P hPm)
      have h := hscore P.card hd
      have hs : 0<Real.sqrt (P.card:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
      rw [widthScore,div_le_iff₀ hs] at h
      simpa [nsmul_eq_mul] using h
    calc
      _ ≤ ∑ P∈S.parts r, C*Real.sqrt P.card := sum_le_sum hpart
      _ = C*partMass S r := (mul_sum ..).symm
      _ ≤ C*p := mul_le_mul_of_nonneg_left (hmass r) hC
  have hu := partition_of_real_record_scheme S (fun _ => c) (fun _ => hc.le)
  have hb : partition n (fun _ => c) ≤ Real.exp (d+m*L+C*p) := by
    apply hu.trans
    calc
      _ ≤ ∑ _r : S.records, Real.exp (m*L)*Real.exp (C*p) := by
        apply sum_le_sum
        intro r _
        have hP' (P : Finset ℕ) : 0 < 1+∑ _x∈P,c := by
          have hh : 0≤∑ _x∈P,c := sum_nonneg (fun _ _ => hc.le)
          linarith
        exact mul_le_mul (hRm r) (hProd r) (prod_nonneg (fun P _ => (hP' P).le)) (Real.exp_pos _).le
      _ = (S.records.card:ℝ)*(Real.exp (m*L)*Real.exp (C*p)) := by simp [nsmul_eq_mul]
      _ ≤ Real.exp d*(Real.exp (m*L)*Real.exp (C*p)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [Real.exp_add,Real.exp_add]; ring
  have ht := Real.log_le_log (partition_pos n _ (fun _ => hc.le)) hb
  simpa only [Real.log_exp,L] using ht

#print axioms homogeneous_log_upper

def RuzsaModularSeeds : Prop :=
  ∀ q : ℕ, Nat.Prime q → ∃ B : Finset ℕ,
    B.card=q-1 ∧ (∀ r∈B,r<q*(q-1)) ∧ ModularSidon (q*(q-1)) B

def PrimeNearBelow : Prop :=
  ∀ eta : ℝ, 0<eta → eta<1 → ∃ X : ℝ, ∀ x≥X,
    ∃ q : ℕ, Nat.Prime q ∧ (1-eta)*x≤q ∧ (q:ℝ)≤x

theorem near_full_modular_width (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (a : ℕ) (ha : 0<a) (eta : ℝ) (heta : 0<eta) (het : eta<1) :
    ∃ N : ℕ, ∀ n≥N, ∃ M : ℕ, ∃ B : Finset ℕ,
      0<M ∧ a*M≤n ∧ ((1-eta)*Real.sqrt n/Real.sqrt a≤B.card) ∧
      (∀ r∈B,r<M) ∧ ModularSidon M B := by
  obtain ⟨X,hX⟩ := pnt (eta/2) (by linarith) (by linarith)
  let Y := max X (2/eta)
  have hY : 0<Y := lt_of_lt_of_le (div_pos (by norm_num) heta) (le_max_right ..)
  obtain ⟨N,hN⟩ := exists_nat_gt ((a:ℝ)*Y^2)
  refine ⟨N,?_⟩
  intro n hn
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb : (a:ℝ)*Y^2≤n := hN.le.trans (by exact_mod_cast hn)
  let s := Real.sqrt (n/(a:ℝ))
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=(n:ℝ)/a := Real.sq_sqrt (by positivity)
  have hsy : Y≤s := by
    have hys : Y^2≤s^2 := by rw [hs2,le_div_iff₀ ha']; nlinarith
    nlinarith
  obtain ⟨q,hq,hlo,hhi⟩ := hX s ((le_max_left ..).trans hsy)
  obtain ⟨B,hB,hr,hmod⟩ := seed q hq
  have hq0 := hq.two_le
  let M := q*(q-1)
  have hMq : (M:ℝ)≤(q:ℝ)^2 := by
    have h0 : q*(q-1)≤q*q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    have h' : M≤q^2 := by simpa [M,pow_two] using h0
    exact_mod_cast h'
  have hMa : a*M≤n := by
    have h := mul_le_mul_of_nonneg_left (hMq.trans
      (pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 2)) ha'.le
    rw [hs2, mul_div_cancel₀] at h
    · exact_mod_cast h
    · exact ha'.ne'
  have hBreal : (B.card:ℝ)=(q:ℝ)-1 := by
    rw [hB,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have he : 1≤eta*s/2 := by
    have hp := (le_max_right X (2/eta)).trans hsy
    rw [div_le_iff₀ heta] at hp
    rw [mul_comm] at hp
    linarith
  have hbs : (1-eta)*s≤B.card := by rw [hBreal]; nlinarith
  refine ⟨M,B,Nat.mul_pos hq.pos (by omega),hMa,?_,hr,hmod⟩
  rw [mul_div_assoc,←Real.sqrt_div (Nat.cast_nonneg n)]
  exact hbs

def WidthMaximum (c C : ℝ) (a : ℕ) : Prop :=
  0<a ∧ C=widthScore a c ∧ ∀ b : ℕ, 0<b → widthScore b c≤C

def YangHomogeneousInput : Prop :=
  ∀ delta : ℝ, 0<delta → ∃ N : ℕ, ∀ n≥N, ∃ S : RecordScheme n,
    (S.records.card:ℝ)≤Real.exp (delta*Real.sqrt n) ∧
    (∀ r, ((S.removed r).card:ℝ)≤delta*Real.sqrt n) ∧
    (∀ r, partMass S r≤(1+delta)*Real.sqrt n)

theorem logPressure_converges_for_max (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hMC : WidthMaximum c C a) :
    ∀ eps : ℝ, 0<eps → ∃ N : ℕ, ∀ n≥N, |logPressure n c-C|≤eps := by
  intro eps he
  rcases hMC with ⟨ha,hC,hmax⟩
  have hs : 0<Real.sqrt (a:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast ha)
  have hL : 0≤Real.log (max 1 c) := Real.log_nonneg (le_max_left ..)
  have hlog : 0≤Real.log (1+(a:ℝ)*c) :=
    Real.log_nonneg (by
      have haux : 0≤(a:ℝ)*c := by positivity
      linarith)
  have hC0 : 0≤C := by rw [hC,widthScore]; exact div_nonneg hlog hs.le
  let D := 2+Real.log (max 1 c)+C+eps
  have hD : 0<D := by dsimp [D]; linarith
  let eta := eps/D
  have hη0 : 0<eta := div_pos he hD
  have hη1 : eta<1 := by
    dsimp [eta]
    rw [div_lt_one hD]
    dsimp [D]
    linarith
  have hbudget : eta*(1+Real.log (max 1 c)+C)≤eps := by
    dsimp [eta]
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) he.le
  obtain ⟨N₁,h₁⟩ := near_full_modular_width seed pnt a ha eta hη0 hη1
  obtain ⟨N₂,h₂⟩ := Y eta hη0
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro n hn
  have hn0 : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hnS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hn0)
  obtain ⟨M,B,hM,han,hB,hr,hS⟩ := h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨S,hS1,hS2,hS3⟩ := h₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hu := homogeneous_log_upper S c C (eta*Real.sqrt ↑n) ((1+eta)*Real.sqrt ↑n)
    (eta*Real.sqrt ↑n) hc (by positivity) (by positivity) hC0 hmax hS1 hS2 hS3
  have hlo := logWidthLower B hM hr hS han c hc
  have hLB := (mul_le_mul_of_nonneg_right hB hlog).trans hlo
  apply abs_le.mpr
  unfold logPressure
  constructor
  · have hbudget' : eta*C≤eps := by
      have hp := mul_nonneg hη0.le hL
      nlinarith
    have hlow : (1-eta)*C*Real.sqrt n≤Real.log (partition n fun _ => c) := by
      rw [hC,widthScore]
      calc
        _ = ((1-eta)*Real.sqrt n/Real.sqrt a)*Real.log (1+(a:ℝ)*c) := by ring
        _ ≤ _ := hLB
    have hh := (le_div_iff₀ hnS).mpr hlow
    exact by nlinarith
  · have hh : Real.log (partition n fun _ => c)/Real.sqrt n ≤
        C+eta*(1+Real.log (max 1 c)+C) := by
      apply (div_le_iff₀ hnS).mpr
      calc
        _ ≤ _ := hu
        _ = _ := by ring
    linarith

#print axioms near_full_modular_width
#print axioms logPressure_converges_for_max

lemma log_bound_double_sqrt {x : ℝ} (hx : 1≤x) :
    Real.log x≤4*Real.sqrt (Real.sqrt x) := by
  have hp : 0<x := by linarith
  have hr : 0<Real.sqrt (Real.sqrt x) := by positivity
  have hh := Real.log_le_sub_one_of_pos hr
  have h1 : Real.log x=2*Real.log (Real.sqrt x) := by
    have hs := Real.sq_sqrt hp.le
    nth_rw 1 [←hs]
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log (Real.sqrt x)=2*Real.log (Real.sqrt (Real.sqrt x)) := by
    have hs := Real.sq_sqrt (Real.sqrt_nonneg x)
    nth_rw 1 [←hs]
    rw [Real.log_pow]
    norm_num
  linarith

lemma widthScore_upper_decay (a : ℕ) (ha : 0<a) (c H : ℝ) (hc : 0<c) (hch : c≤H) :
    widthScore a c ≤ 4*Real.sqrt (Real.sqrt (1+H))/Real.sqrt (Real.sqrt a) := by
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
  have hH : 0<H := lt_of_lt_of_le hc hch
  have hr : 1≤1+(a:ℝ)*c := by
    have hp := mul_nonneg ha0.le hc.le
    linarith
  have hm : 1+(a:ℝ)*c≤(a:ℝ)*(1+H) := by
    have h := mul_le_mul_of_nonneg_left hch ha0.le
    linarith
  have he := (log_bound_double_sqrt hr).trans
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hm))) (by norm_num : (0:ℝ)≤4))
  have hprod : Real.sqrt (Real.sqrt ((a:ℝ)*(1+H))) =
      Real.sqrt (Real.sqrt a)*Real.sqrt (Real.sqrt (1+H)) := by
    rw [Real.sqrt_mul ha0.le,Real.sqrt_mul (Real.sqrt_nonneg _)]
  rw [hprod] at he
  have hsa : 0<Real.sqrt (a:ℝ) := by positivity
  have hs2 : (Real.sqrt (Real.sqrt (a:ℝ)))^2=Real.sqrt a := Real.sq_sqrt hsa.le
  have hsp : 0<Real.sqrt (Real.sqrt (a:ℝ)) := by positivity
  unfold widthScore
  calc
    _ ≤ (4*(Real.sqrt (Real.sqrt a)*Real.sqrt (Real.sqrt (1+H))))/Real.sqrt a :=
      div_le_div_of_nonneg_right he hsa.le
    _ = (4*(Real.sqrt (Real.sqrt a)*Real.sqrt (Real.sqrt (1+H))))/(Real.sqrt (Real.sqrt a))^2 := by rw [hs2]
    _ = _ := by field_simp

lemma finite_width_search (l H : ℝ) (hl : 0<l) (hlH : l≤H) :
    ∃ A : ℕ, 0<A ∧ ∀ c : ℝ, l≤c → c≤H → ∀ a>A, widthScore a c<widthScore 1 c := by
  let b := Real.log (1+l)
  have hb : 0<b := Real.log_pos (by linarith)
  let D := 4*Real.sqrt (Real.sqrt (1+H))
  have hD : 0<D := by dsimp [D]; have h := lt_of_lt_of_le hl hlH; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 ((D/b)^4))
  have ha1 : (1:ℝ)<A := (le_max_left ..).trans_lt hA
  refine ⟨A,by exact_mod_cast (zero_lt_one.trans ha1),?_⟩
  intro c hlc hcH a ha
  have ha' : (A:ℝ)<a := by exact_mod_cast ha
  have ha0 : 0<a := by omega
  have hd : (D/b)^4<(a:ℝ) := (le_max_right ..).trans_lt (hA.trans ha')
  have hsa : 0<Real.sqrt (Real.sqrt (a:ℝ)) := by positivity
  have hs2 : (Real.sqrt (Real.sqrt (a:ℝ)))^4=(a:ℝ) := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg a)]
  have hpow : D/b<Real.sqrt (Real.sqrt (a:ℝ)) := by
    by_contra! hh
    have hz := pow_le_pow_left₀ hsa.le hh 4
    rw [hs2] at hz
    exact hd.not_ge hz
  have h1 : D / Real.sqrt (Real.sqrt (a:ℝ))<b := by
    rw [div_lt_iff₀ hsa]
    rw [div_lt_iff₀ hb] at hpow
    simpa [mul_comm] using hpow
  have h2 : b≤widthScore 1 c := by
    unfold widthScore
    simp only [Nat.cast_one,Real.sqrt_one,one_mul,div_one]
    exact Real.log_le_log (by linarith) (by linarith)
  exact (widthScore_upper_decay a ha0 c H (hl.trans_le hlc) hcH).trans_lt (h1.trans_le h2)

theorem width_maximum_exists (c : ℝ) (hc : 0<c) :
    ∃ a C, WidthMaximum c C a := by
  classical
  obtain ⟨A,hA,htail⟩ := finite_width_search c c hc le_rfl
  let S := Icc (1:ℕ) A
  obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun a => widthScore a c)
    (show S.Nonempty from ⟨1,mem_Icc.mpr ⟨le_rfl,hA⟩⟩)
  refine ⟨a,widthScore a c, (mem_Icc.mp ha).1,rfl,?_⟩
  intro b hb
  by_cases hh : b≤A
  · exact hmax b (mem_Icc.mpr ⟨hb,hh⟩)
  · exact (htail c le_rfl le_rfl b (lt_of_not_ge hh)).le.trans
      (hmax 1 (mem_Icc.mpr ⟨le_rfl,hA⟩))

#print axioms width_maximum_exists

theorem logPressure_uniform_on_compact (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangHomogeneousInput) (l H : ℝ) (hl : 0<l) (hlH : l≤H) :
    ∀ eps : ℝ, 0<eps → ∃ N : ℕ, ∀ n≥N, ∀ c∈Set.Icc l H,
      ∀ a C, WidthMaximum c C a → |logPressure n c-C|≤eps := by
  classical
  intro eps he
  obtain ⟨A,hA,htail⟩ := finite_width_search l H hl hlH
  let U := Real.log (1+(A:ℝ)*H)
  let L := Real.log (max 1 H)
  have hH := lt_of_lt_of_le hl hlH
  have hU : 0≤U := by
    unfold U
    have h : (0:ℝ)≤(A:ℝ)*H := by positivity
    exact Real.log_nonneg (by linarith)
  have hL : 0≤L := Real.log_nonneg (le_max_left ..)
  let D := 2+U+L+eps
  have hD : 0<D := by dsimp [D]; linarith
  let eta := eps/D
  have hη0 : 0<eta := div_pos he hD
  have hη1 : eta<1 := by dsimp [eta]; rw [div_lt_one hD]; dsimp [D]; linarith
  have hbudget : eta*(1+U+L)≤eps := by
    dsimp [eta]
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) he.le
  have hB (a : ℕ) (ha : 0<a) := near_full_modular_width seed pnt a ha eta hη0 hη1
  let P (a n : ℕ) : Prop := ∃ M : ℕ, ∃ B : Finset ℕ,
      0<M ∧ a*M≤n ∧ ((1-eta)*Real.sqrt n/Real.sqrt a≤B.card) ∧
      (∀ r∈B,r<M) ∧ ModularSidon M B
  have hm (T : Finset ℕ) : ∃ N : ℕ, ∀ n≥N, ∀ a∈T, 0<a → P a n := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a T ha ih =>
      obtain ⟨N₁,h₁⟩ := ih
      by_cases h : 0<a
      · obtain ⟨N₂,h₂⟩ := hB a h
        refine ⟨max N₁ N₂,?_⟩
        intro n hn b hb hb0
        rcases mem_insert.mp hb with rfl|hh
        · exact h₂ n ((le_max_right _ _).trans hn)
        · exact h₁ n ((le_max_left _ _).trans hn) b hh hb0
      · refine ⟨N₁,?_⟩
        intro n hn b hb hb0
        rcases mem_insert.mp hb with rfl|hh
        · contradiction
        · exact h₁ n hn b hh hb0
  obtain ⟨N₁,h₁⟩ := hm (Finset.Icc 1 A)
  obtain ⟨N₂,h₂⟩ := Y eta hη0
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro n hn c hc a C hMC
  obtain ⟨ha,hCa,hmax⟩ := hMC
  have hc0 : 0<c := hl.trans_le hc.1
  have ha' : a≤A := by
    by_contra! hh
    have hx := htail c hc.1 hc.2 a hh
    have hh0 := hmax 1 Nat.zero_lt_one
    linarith
  have hC0 : 0≤C := by
    rw [hCa,widthScore]
    apply div_nonneg (Real.log_nonneg _) (by positivity)
    have h : 0≤(a:ℝ)*c := by positivity
    linarith
  have hCU : C≤U := by
    have hsa : 1≤Real.sqrt (a:ℝ) := by
      have h1 : (1:ℝ)≤a := by exact_mod_cast ha
      simpa using (Real.sqrt_le_sqrt h1)
    have hc' : (a:ℝ)*c≤(A:ℝ)*H :=
      mul_le_mul (by exact_mod_cast ha') hc.2 hc0.le (by positivity)
    rw [hCa,widthScore]
    apply (div_le_iff₀ (by linarith)).mpr
    have hLog : Real.log (1+(a:ℝ)*c)≤U := Real.log_le_log (by positivity)
      (show 1+(a:ℝ)*c≤1+(A:ℝ)*H by linarith)
    exact hLog.trans (by have hh := mul_le_mul_of_nonneg_left hsa hU; simpa using hh)
  have hLc : Real.log (max 1 c)≤L :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl hc.2)
  have hn0 : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hnS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hn0)
  obtain ⟨M,B,hM,han,hB,hr,hS⟩ :=
    h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) a (mem_Icc.mpr ⟨ha,ha'⟩) ha
  obtain ⟨S,hS1,hS2,hS3⟩ := h₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hu := homogeneous_log_upper S c C (eta*Real.sqrt ↑n) ((1+eta)*Real.sqrt ↑n)
    (eta*Real.sqrt ↑n) hc0 (by positivity) (by positivity) hC0 hmax hS1 hS2 hS3
  have hlo := logWidthLower B hM hr hS han c hc0
  have hlog : 0≤Real.log (1+(a:ℝ)*c) := Real.log_nonneg (by
    have h : (0:ℝ)≤(a:ℝ)*c := by positivity
    linarith)
  have hLB := (mul_le_mul_of_nonneg_right hB hlog).trans hlo
  apply abs_le.mpr
  unfold logPressure
  constructor
  · have hbudget' : eta*C≤eps := by
      have hh : C≤1+U+L := by linarith
      exact (mul_le_mul_of_nonneg_left hh hη0.le).trans hbudget
    have hlow : (1-eta)*C*Real.sqrt n≤Real.log (partition n fun _ => c) := by
      rw [hCa,widthScore]
      calc
        _ = ((1-eta)*Real.sqrt n/Real.sqrt a)*Real.log (1+(a:ℝ)*c) := by ring
        _ ≤ _ := hLB
    have hh := (le_div_iff₀ hnS).mpr hlow
    nlinarith
  · have hh : Real.log (partition n fun _ => c)/Real.sqrt n ≤
        C+eta*(1+Real.log (max 1 c)+C) := by
      apply (div_le_iff₀ hnS).mpr
      calc
        _ ≤ _ := hu
        _ = _ := by ring
    have hbud : eta*(1+Real.log (max 1 c)+C)≤eps :=
      (mul_le_mul_of_nonneg_left (by linarith) hη0.le).trans hbudget
    linarith

#print axioms logPressure_uniform_on_compact
end OSP.WeightedSidon
