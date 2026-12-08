import WeightedSidonSpatialPressure
open Finset BigOperators
namespace OSP.WeightedSidon

noncomputable def weightedEvent (n : ℕ) (c : ℝ) (B : Finset ℕ→Prop) : ℝ := by
  classical
  exact (∑ A∈(sidonFamily n).filter B,c^A.card)/partition n (fun _ => c)

lemma tilted_term (A : Finset ℕ) (c h : ℝ) (l b : ℤ) :
    (∏ x∈A,siteTilt c h l b x)=c^A.card*Real.exp (h*(countBand (band l b) A:ℝ)) := by
  classical
  unfold siteTilt
  rw [prod_mul_distrib,prod_const,←Real.exp_sum,←mul_sum]
  have hb (x : ℕ) : band l b x=if band l b x=1 then (1:ℝ) else 0 := by
    rcases band_value l b x with h0 | h1
    · simp [h0]
    · simp [h1]
  have ht : (∑ x∈A,band l b x) = (countBand (band l b) A:ℝ) := by
    calc
      _ = ∑ x∈A, if band l b x=1 then (1:ℝ) else 0 := sum_congr rfl (fun x _ => hb x)
      _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [ht]

lemma weighted_event_markov {n : ℕ} {c h z : ℝ} (hc : 0<c) (l b : ℤ)
    (B : Finset ℕ→Prop) (hB : ∀ A∈sidonFamily n, B A → z≤h*(countBand (band l b) A:ℝ)) :
    weightedEvent n c B ≤
      Real.exp (Real.log (partition n (siteTilt c h l b))-
        Real.log (partition n (fun _ => c))-z) := by
  classical
  let P := partition n (fun _ => c)
  let Q := partition n (siteTilt c h l b)
  let E := (sidonFamily n).filter B
  have hP := partition_pos n (fun _ => c) (fun _ => hc.le)
  have hQ := partition_pos n (siteTilt c h l b) (fun x => (siteTilt_pos c h l b hc x).le)
  have hZ : Real.exp z * (∑ A∈E,c^A.card)≤Q := by
    rw [Finset.mul_sum]
    calc
      _≤∑ A∈E, ∏ x∈A,siteTilt c h l b x := by
        apply sum_le_sum
        intro A ha
        have hz := hB A (mem_filter.mp ha).1 (mem_filter.mp ha).2
        rw [tilted_term,mul_comm (Real.exp z)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (by positivity)
      _≤_ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _ =>
        prod_nonneg (fun x _ => (siteTilt_pos c h l b hc x).le))
  change (∑ A∈E,c^A.card)/P≤ Real.exp (Real.log Q-Real.log P-z)
  rw [Real.exp_sub,Real.exp_sub,Real.exp_log hP,Real.exp_log hQ]
  apply (div_le_iff₀ (show 0<P from hP)).mpr
  have hh := (le_div_iff₀ (Real.exp_pos z)).mpr (show (∑ A∈E,c^A.card)*Real.exp z≤Q by rwa [mul_comm])
  have h' : Q/P/Real.exp z*P=Q/Real.exp z := by
    have h : 0<P := hP
    field_simp [h.ne']
  rwa [h']

lemma weighted_event_union_bound {ι : Type*} [DecidableEq ι] {n : ℕ} {c : ℝ} (hc : 0<c)
    (I : Finset ι) (B : ι→Finset ℕ→Prop) :
    weightedEvent n c (fun A => ∃ i∈I, B i A)≤∑ i∈I,weightedEvent n c (B i) := by
  classical
  unfold weightedEvent
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (partition_pos n _ (fun _ => hc.le)).le)
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro A _
  by_cases hh : ∃ i∈I, B i A
  · obtain ⟨i,hi,hB⟩ := hh
    rw [if_pos ⟨i,hi,hB⟩]
    have h := Finset.single_le_sum (f:=fun i => if B i A then c^A.card else 0)
      (fun _ _ => by split <;> positivity) hi
    simpa only [if_pos hB] using h
  · rw [if_neg hh]
    exact sum_nonneg (fun i _ => by split <;> positivity)

noncomputable def bandCenter (n : ℕ) (T : ℝ) (l b : ℤ) : ℝ :=
  T*(bandLength l b:ℝ)/Real.sqrt n

theorem eventually_two_signed_tails (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangSpatialInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (hun : ∀ b : ℕ, 0<b → b≠a → widthScore b c<C) (eps : ℝ) (he : 0<eps) :
    ∃ d : ℝ, 0<d ∧ ∃ N : ℕ, ∀ n≥N, ∀ l b : ℤ, 1≤l → b≤n →
      weightedEvent n c (fun A => bandCenter n (typicalCoeff c a) l b + eps*Real.sqrt n <
        countBand (band l b) A) ≤ Real.exp (-d*Real.sqrt n) ∧
      weightedEvent n c (fun A => (countBand (band l b) A:ℝ) <
        bandCenter n (typicalCoeff c a) l b - eps*Real.sqrt n) ≤ Real.exp (-d*Real.sqrt n) := by
  classical
  obtain ⟨h₀,hS,hTilt⟩ := eventual_tilt_pressure_upper Y hc hmax hun
  have hC : 0<C := by
    rw [hmax.2.1,widthScore]
    have ha : (0:ℝ)<a := by exact_mod_cast hmax.1
    exact div_pos (Real.log_pos (by have h := mul_pos ha hc; linarith)) (by positivity)
  let T := typicalCoeff c a
  let K := 1+T^2/C
  have hK : 0<K := by dsimp [K]; positivity
  let t := min h₀ (eps/(4*K))
  have ht : 0<t := lt_min hS (by positivity)
  have ht0 : t≤h₀ := min_le_left .. 
  have hte : t*K≤eps/4 := by
    have h := (le_div_iff₀ (show 0<4*K by positivity)).mp (min_le_right h₀ (eps/(4*K)))
    nlinarith only [h]
  let η := t*eps/8
  have hη : 0<η := by positivity
  obtain ⟨N₁,h₁⟩ := hTilt t (by rw [abs_of_pos ht]; exact ht0) η hη
  obtain ⟨N₂,h₂⟩ := hTilt (-t) (by rw [abs_neg,abs_of_pos ht]; exact ht0) η hη
  obtain ⟨N₃,h₃⟩ := logPressure_converges_for_max seed pnt (spatial_yang_hom Y) hc hmax η hη
  let d := t*eps/2
  refine ⟨d,by positivity,max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn l b hl hb
  have hN1 : N₁≤n := (le_max_left ..).trans ((le_max_right 1 _).trans hn)
  have hN2 : N₂≤n := (le_max_left ..).trans ((le_max_right N₁ _).trans ((le_max_right 1 _).trans hn))
  have hN3 : N₃≤n := (le_max_right N₂ _).trans ((le_max_right N₁ _).trans ((le_max_right 1 _).trans hn))
  let N := Real.sqrt (n:ℝ)
  have hn0 : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hn)
  have hNp : 0<N := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hN2sq : N^2=n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hLo : (C-η)*N≤Real.log (partition n (fun _ => c)) := by
    have h := (abs_le.mp (h₃ n hN3)).1
    have h' : C-η≤logPressure n c := by linarith
    exact (le_div_iff₀ hNp).mp h'
  have htSq : t^2*K≤t*eps/4 := by nlinarith only [mul_le_mul_of_nonneg_left hte ht.le]
  have hx (s : ℝ) (hs : s=t ∨ s= -t) :
      Real.log (partition n (siteTilt c s l b))≤
        (C+η+t^2*K)*N+s*bandCenter n T l b := by
    have h := hs.elim (fun h => h ▸ h₁ n hN1 l b hl hb)
      (fun h => h ▸ h₂ n hN2 l b hl hb)
    change Real.log (partition n (siteTilt c s l b))/N≤C+(s*T)*(bandLength l b:ℝ)/n+s^2*K+η at h
    have h' := (div_le_iff₀ hNp).mp h
    have hs2 : s^2=t^2 := by rcases hs with rfl | rfl <;> ring
    rw [hs2] at h'
    refine h'.trans_eq ?_
    unfold bandCenter
    change (C+s*T*(bandLength l b:ℝ)/n+t^2*K+η)*N=
      (C+η+t^2*K)*N+s*(T*(bandLength l b:ℝ)/N)
    rw [←hN2sq]
    field_simp
    ring
  have htRate : (2*η+t^2*K-t*eps)*N≤-d*N := by
    apply mul_le_mul_of_nonneg_right _ hNp.le
    dsimp [η,d]
    linarith
  constructor
  · apply (weighted_event_markov (h:=t)
        (z:=t*(bandCenter n T l b+eps*N)) hc l b _ _).trans
    · apply Real.exp_le_exp.mpr
      have h := hx t (Or.inl rfl)
      nlinarith only [h,hLo,htRate]
    · intro A _ hB
      exact mul_le_mul_of_nonneg_left hB.le ht.le
  · apply (weighted_event_markov (h:=-t)
        (z:=(-t)*(bandCenter n T l b-eps*N)) hc l b _ _).trans
    · apply Real.exp_le_exp.mpr
      have h := hx (-t) (Or.inr rfl)
      nlinarith only [h,hLo,htRate]
    · intro A _ hB
      exact mul_le_mul_of_nonpos_left hB.le (neg_nonpos.mpr ht.le)

#print axioms eventually_two_signed_tails

def BadInterval (n : ℕ) (T eps : ℝ) (A : Finset ℕ) : Prop :=
  ∃ l b : ℤ, 1≤l ∧ l≤b ∧ b≤n ∧
      eps*Real.sqrt n < |(countBand (band l b) A:ℝ)-bandCenter n T l b|

lemma polynomial_tail_absorption (d : ℝ) (hd : 0<d) :
    ∃ N : ℕ, ∀ n≥N, (2*(n:ℝ)^2)*Real.exp (-d*Real.sqrt n)≤Real.exp (-(d/2)*Real.sqrt n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((18/d)^4))
  refine ⟨N,?_⟩
  intro n hn
  have hNn : (N:ℝ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := (le_max_left ..).trans (hN.le.trans hNn)
  have hn0 : (0:ℝ)<n := by linarith
  let x := Real.sqrt (Real.sqrt (n:ℝ))
  have hx : 0<x := by positivity
  have hx1 : 1≤x := by
    have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hn1)
    simpa [x] using h1
  have hx2 : x^2=Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx4 : x^4=n := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hx2,Real.sq_sqrt hn0.le]
  have hh : 18/d<x := by
    by_contra! h
    have hz := pow_le_pow_left₀ hx.le h 4
    rw [hx4] at hz
    exact ((le_max_right (1:ℝ) ((18/d)^4)).trans_lt (hN.trans_le hNn)).not_ge hz
  have hD := (div_lt_iff₀ hd).mp hh
  have hs : Real.log (2*(n:ℝ)^2)≤(d/2)*Real.sqrt n := by
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have h := log_bound_double_sqrt hn1
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num at *
    rw [←hx2]
    change Real.log 2 + 2*Real.log (n:ℝ) ≤ d/2*x^2
    change Real.log (n:ℝ)≤4*x at h
    nlinarith only [h2,h,hx1,mul_le_mul_of_nonneg_left hD.le hx.le]
  rw [←Real.exp_log (show 0<2*(n:ℝ)^2 by positivity),←Real.exp_add,Real.exp_le_exp]
  linarith

theorem weighted_sidon_spatial_profile (seed : RuzsaModularSeeds) (pnt : PrimeNearBelow)
    (Y : YangSpatialInput) {a : ℕ} {c C : ℝ} (hc : 0<c) (hmax : WidthMaximum c C a)
    (hun : ∀ b : ℕ, 0<b → b≠a → widthScore b c<C) :
    ∀ eps : ℝ, 0<eps → ∃ d : ℝ, 0<d ∧ ∃ N : ℕ, ∀ n≥N,
      weightedEvent n c (BadInterval n (typicalCoeff c a) eps) ≤ Real.exp (-d*Real.sqrt n) := by
  classical
  intro eps he
  obtain ⟨d,hd,N₁,h₁⟩ := eventually_two_signed_tails seed pnt Y hc hmax hun eps he
  obtain ⟨N₂,h₂⟩ := polynomial_tail_absorption d hd
  refine ⟨d/2,by positivity,max N₁ N₂,?_⟩
  intro n hn
  let T := typicalCoeff c a
  let J := Icc (1:ℤ) (n:ℤ)
  let I := (J ×ˢ J) ×ˢ (univ : Finset Bool)
  let B (i : (ℤ×ℤ)×Bool) (A : Finset ℕ) : Prop :=
    if i.2 then bandCenter n T i.1.1 i.1.2+eps*Real.sqrt n < countBand (band i.1.1 i.1.2) A
    else (countBand (band i.1.1 i.1.2) A:ℝ) < bandCenter n T i.1.1 i.1.2-eps*Real.sqrt n
  have hE : weightedEvent n c (BadInterval n T eps)≤
      weightedEvent n c (fun A => ∃ i∈I,B i A) := by
    unfold weightedEvent
    apply div_le_div_of_nonneg_right _ (partition_pos n _ (fun _ => hc.le)).le
    apply sum_le_sum_of_subset_of_nonneg _ (fun A _ _ => by positivity)
    intro A hA
    obtain ⟨hl,hh⟩ := mem_filter.mp hA
    simp only [mem_filter]
    refine ⟨hl,?_⟩
    obtain ⟨l,b,hL,hLB,hB,hbad⟩ := hh
    have hx : l∈J := mem_Icc.mpr ⟨hL,hLB.trans hB⟩
    have hy : b∈J := mem_Icc.mpr ⟨hL.trans hLB,hB⟩
    by_cases h : (countBand (band l b) A:ℝ) - bandCenter n T l b≤0
    · use ((l,b),false)
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_univ _⟩,?_⟩
      simp only [B,Bool.false_eq_true,if_false]
      rw [abs_of_nonpos h] at hbad
      linarith
    · use ((l,b),true)
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_univ _⟩,?_⟩
      simp only [B,if_true]
      rw [abs_of_pos (lt_of_not_ge h)] at hbad
      linarith
  refine hE.trans ((weighted_event_union_bound hc I B).trans ?_)
  have hh : (∑ i∈I,weightedEvent n c (B i))≤∑ _i∈I,Real.exp (-d*Real.sqrt n) := by
    apply sum_le_sum
    intro i hi
    rcases i with ⟨⟨l,b⟩,t⟩
    have hx := (mem_product.mp (mem_product.mp hi).1).1
    have hy := (mem_product.mp (mem_product.mp hi).1).2
    have h := h₁ n ((le_max_left N₁ N₂).trans hn) l b (mem_Icc.mp hx).1 (mem_Icc.mp hy).2
    cases t with
    | false => exact h.2
    | true => exact h.1
  apply hh.trans
  have hJ : J.card=n := by dsimp [J]; rw [Int.card_Icc]; omega
  have hI : I.card=n*n*2 := by simp [I,hJ,card_product]
  rw [sum_const,nsmul_eq_mul,hI]
  push_cast
  rw [show (n:ℝ)*n*2=2*(n:ℝ)^2 by ring]
  exact h₂ n ((le_max_right N₁ N₂).trans hn)

#print axioms weighted_sidon_spatial_profile
end OSP.WeightedSidon
