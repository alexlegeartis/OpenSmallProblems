import BorsukSevenXCoreAngular
open scoped BigOperators
namespace OSP.Borsuk

theorem xcore_keep_weak_scalar {a e u v A g n d : ℝ} (hx : XCoreScalar a e u v)
    (ha : 17/200 ≤ a) (ha' : a ≤ 40825/100000) (he' : e ≤ 44722/100000)
    (hg : 0 ≤ g) (hgA : g ≤ A) (hn : 0 ≤ n)
    (hd : d ≤ (19/100)*(A+n)+(14/100)*g) :
    -(17/200)*n ≤ a*A-e*d+g*(v+e-u) := by
  obtain ⟨ha0,he,hu,hu',hev,henergy⟩ := hx
  have hnv : 0 ≤ v := he.trans hev
  have hAu : 0 ≤ A := hg.trans hgA
  have huv := pow_le_pow_left₀ hu hu' 2
  have hq := mul_nonneg he (sub_nonneg.mpr hev)
  have hdq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
    (show a-735/1000 ≤ 0 by linarith only [ha'])
  have hS : (82/100-a)^2 ≤ (v+e)^2 := by
    nlinarith only [huv,hq,hdq,henergy]
  have hS' : 82/100-a ≤ v+e := by
    nlinarith only [hS,add_nonneg hnv he]
  have hJ : (148/1000:ℝ)-a ≤ v+e-u := by linarith only [hS',hu']
  have hgJ := mul_le_mul_of_nonneg_left hJ hg
  have hAd := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hgA)
  have hAN := add_nonneg hAu hn
  have hbound := mul_le_mul_of_nonneg_left hd he
  have hE := mul_le_mul_of_nonneg_right he' (show 0 ≤ (19/100)*(A+n)+(14/100)*g by positivity)
  nlinarith only [hgJ,hAd,hbound,hE,hAu,hn,hg]

theorem xcore_keep_strong_scalar {a e u v A g n d : ℝ} (hx : XCoreScalar a e u v)
    (ha : 17/200 ≤ a) (ha' : a ≤ 40825/100000) (he' : e ≤ 44722/100000)
    (hg : 0 ≤ g) (hgA : g ≤ A) (hn : 0 ≤ n)
    (hd : d ≤ (23/100)*(A+n)+(17/100)*g) (hd3 : d ≤ 3*g) :
    -(17/200)*n ≤ a*A-e*d+g*(v+e-u) := by
  obtain ⟨ha0,he,hu,hu',hev,henergy⟩ := hx
  have hnv : 0 ≤ v := he.trans hev
  have hAu : 0 ≤ A := hg.trans hgA
  have hAN := add_nonneg hAu hn
  have hD : 0 ≤ (23/100)*(A+n)+(17/100)*g := by positivity
  have hcap := mul_le_mul_of_nonneg_left hd (by norm_num : 0 ≤ (368/1000:ℝ))
  by_cases hE : e ≤ 368/1000
  · have huv := pow_le_pow_left₀ hu hu' 2
    have hq := mul_nonneg he (sub_nonneg.mpr hev)
    have hdq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
      (show a-735/1000 ≤ 0 by linarith only [ha'])
    have hS : (82/100-a)^2 ≤ (v+e)^2 := by
      nlinarith only [huv,hq,hdq,henergy]
    have hS' : 82/100-a ≤ v+e := by
      nlinarith only [hS,add_nonneg hnv he]
    have hJ : (148/1000:ℝ)-a ≤ v+e-u := by linarith only [hS',hu']
    have hgJ := mul_le_mul_of_nonneg_left hJ hg
    have hAd := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hgA)
    have hbound := mul_le_mul_of_nonneg_left hd he
    have hecap := mul_le_mul_of_nonneg_right hE hD
    nlinarith only [hgJ,hAd,hbound,hecap,hAu,hn,hg]
  · let t := e-368/1000
    have ht : 0 ≤ t := sub_nonneg.mpr (le_of_not_ge hE)
    have htr : e=t+(368/1000:ℝ) := by dsimp [t]; ring
    have haSq := pow_le_pow_left₀ (by norm_num : 0 ≤ (17/200:ℝ)) ha 2
    have heSq := pow_le_pow_left₀ he hev 2
    have huSq : u^2 ≤ (84/125-2*t)^2 := by
      rw [htr] at heSq henergy
      nlinarith only [henergy,haSq,heSq,ht,sq_nonneg t]
    have hU0 : 0 ≤ (84/125:ℝ)-2*t := by linarith only [htr,he']
    have hU : u ≤ (84/125:ℝ)-2*t := by nlinarith only [huSq,hU0,hu]
    have hJ : (64/1000:ℝ)+4*t ≤ v+e-u := by linarith only [hU,hev,htr]
    have hgJ := mul_le_mul_of_nonneg_left hJ hg
    have haA := mul_le_mul_of_nonneg_right ha hAu
    have htd := mul_le_mul_of_nonneg_left hd3 ht
    have htg := mul_nonneg ht hg
    rw [htr] at hgJ ⊢
    nlinarith only [hgJ,haA,hcap,htd,htg,hAu,hn,hg]

theorem xcore_amplitude_bounds {x : Fin 6 → ℝ} {i : Fin 6} {e : ℝ}
    (ex : energy x=1) (hi : i≠0) (ha : 17/200 ≤ x 0) (he : x 0 ≤ e)
    (hxi : x i= -e) (h : ∀ k,k≠0 → k≠i → e ≤ x k) :
    x 0 ≤ 40825/100000 ∧ e ≤ 44722/100000 := by
  have ha0 : 0 ≤ x 0 := by linarith only [ha]
  have he0 : 0 ≤ e := ha0.trans he
  have hE := energy_bound_for_core ex hi he0 hxi h
  have hE' := pow_le_pow_left₀ ha0 he 2
  constructor
  · nlinarith only [hE,hE',ha0]
  · nlinarith only [hE,sq_nonneg (x 0),he0]

theorem seven_keep_minus_odd_distinct {x y : Fin 6 → ℝ} {i j : Fin 6} {e g n : ℝ}
    (ex : energy x=1) (hij : i≠j) (hi : i≠0) (hj : j≠0)
    (ha : 17/200 ≤ x 0) (he : x 0 ≤ e) (hxi : x i= -e)
    (hxp : ∀ k, k≠0 → k≠i → e ≤ x k ∧ x k ≤ 84/125)
    (hg : 0 ≤ g) (hgA : g ≤ y 0) (hyj : y j= -g)
    (hyp : ∀ k, k≠0 → k≠j → g ≤ y k) (hn : 0 ≤ n)
    (keep : let d := y i-(∑ k ∈ xcoreCommon i j,y k)+2*g
      (d ≤ (19/100)*(y 0+n)+(14/100)*g) ∨
      (d ≤ (23/100)*(y 0+n)+(17/100)*g ∧ d ≤ 3*g)) :
    -(17/200)*n ≤ coordinatesDot x y := by
  have ha0 : 0 ≤ x 0 := by linarith only [ha]
  have he0 : 0 ≤ e := ha0.trans he
  obtain ⟨v,hV,hVX⟩ := xcore_data_three ex hij hi hj ha0 he0 hxi hxp
  obtain ⟨ha',he'⟩ := xcore_amplitude_bounds ex hi ha he hxi (fun k hk hk' => (hxp k hk hk').1)
  have hc : -(17/200)*n ≤ x 0*y 0-e*(y i-(∑ k ∈ xcoreCommon i j,y k)+2*g)+g*(v+e-x j) := by
    rcases keep with h|⟨h,h'⟩
    · exact xcore_keep_weak_scalar hV ha ha' he' hg hgA hn h
    · exact xcore_keep_strong_scalar hV ha ha' he' hg hgA hn h h' 
  let D := others i j
  let T := xcoreCommon i j
  have h0D : (0:Fin 6) ∈ D := mem_others.mpr ⟨Ne.symm hj,Ne.symm hi⟩
  have hTc : T.card=3 := by
    change (D.erase 0).card=3
    rw [Finset.card_erase_of_mem h0D,show D.card=4 from others_card hij]
  have hs := sum_split_pair (fun k => x k*y k) hij
  have ht := Finset.sum_erase_add D (fun k => x k*y k) h0D
  change (∑ k ∈ T,x k*y k)+x 0*y 0=∑ k ∈ D,x k*y k at ht
  change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x i*y i+x j*y j at hs
  rw [hxi,hyj,neg_mul,mul_neg] at hs
  have hp : (∑ k ∈ T,(g*x k+e*y k-e*g)) ≤ ∑ k ∈ T,x k*y k := by
    apply Finset.sum_le_sum
    intro k hk
    have hk0 := Finset.mem_erase.mp hk
    have hk' := mem_others.mp hk0.2
    have h1 := sub_nonneg.mpr (hxp k hk0.1 hk'.2).1
    have h2 := sub_nonneg.mpr (hyp k hk0.1 hk'.1)
    nlinarith only [mul_nonneg h1 h2]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      show T.card=3 from hTc,Nat.cast_ofNat] at hp
  have hv := mul_le_mul_of_nonneg_left hVX hg
  change g*(2*e+v) ≤ g*(∑ k ∈ T,x k) at hv
  nlinarith only [hc,hp,hs,ht,hv]

theorem seven_keep_minus_even {x y : Fin 6 → ℝ} {i : Fin 6} {e n : ℝ}
    (ex : energy x=1) (hi : i≠0)
    (ha : 17/200 ≤ x 0) (he : x 0 ≤ e) (hxi : x i= -e)
    (hxp : ∀ k, k≠0 → k≠i → e ≤ x k)
    (hyn : ∀ k, 0 ≤ y k) (hn : 0 ≤ n)
    (keep : y i-(∑ k ∈ others 0 i,y k) ≤ (19/100)*(y 0+n)) :
    -(17/200)*n ≤ coordinatesDot x y := by
  have he0 : 0 ≤ e := by linarith only [ha,he]
  obtain ⟨_,he'⟩ := xcore_amplitude_bounds ex hi ha he hxi hxp
  let D := others (0:Fin 6) i
  have hs := sum_split_pair (fun k => x k*y k) (Ne.symm hi)
  change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x 0*y 0+x i*y i at hs
  rw [hxi,neg_mul] at hs
  have hp : (∑ k ∈ D,e*y k) ≤ ∑ k ∈ D,x k*y k := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := mem_others.mp hk
    exact mul_le_mul_of_nonneg_right (hxp k hk'.2 hk'.1) (hyn k)
  rw [← Finset.mul_sum] at hp
  have hC := mul_le_mul_of_nonneg_left keep he0
  change e*(y i-(∑ k ∈ D,y k)) ≤ _ at hC
  have hE := mul_le_mul_of_nonneg_right he' (show 0 ≤ (19/100)*(y 0+n) by linarith only [hyn 0,hn])
  have hA := mul_le_mul_of_nonneg_right ha (hyn 0)
  nlinarith only [hs,hp,hC,hE,hA,hyn 0,hn]

theorem seven_keep_minus_negative_first {x y : Fin 6 → ℝ} {i : Fin 6} {e : ℝ}
    (hi : i≠0) (ha : 17/200 ≤ x 0) (he : x 0 ≤ e) (hxi : x i= -e)
    (hxp : ∀ k, k≠0 → k≠i → e ≤ x k)
    (hy : RetainedCorner y) (hy0 : y 0 < 0) : 0 ≤ coordinatesDot x y := by
  have he0 : 0 ≤ e := by linarith only [ha,he]
  let D := others (0:Fin 6) i
  have hs := sum_split_pair (fun k => x k*y k) (Ne.symm hi)
  change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x 0*y 0+x i*y i at hs
  rw [hxi,neg_mul] at hs
  have hp : (∑ k ∈ D,e*y k) ≤ ∑ k ∈ D,x k*y k := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := mem_others.mp hk
    have hn : 0 ≤ y k := by linarith only [hy.1.1 k 0 hk'.2,hy0]
    exact mul_le_mul_of_nonneg_right (hxp k hk'.2 hk'.1) hn
  rw [← Finset.mul_sum] at hp
  have ho := retain_six_balance hy hi hy0
  rw [others_symm i 0] at ho
  change 2*(-y 0) ≤ (∑ k ∈ D,y k)-y i at ho
  have hn := mul_le_mul_of_nonneg_left ho he0
  have hA := mul_le_mul_of_nonpos_right he hy0.le
  have hneg := mul_nonneg he0 (neg_nonneg.mpr hy0.le)
  nlinarith only [hp,hs,hn,hA,hneg]

theorem seven_keep_minus_same_negative {x y : Fin 6 → ℝ} {i : Fin 6} {e g : ℝ}
    (hi : i≠0) (ha : 17/200 ≤ x 0) (he : x 0 ≤ e) (hxi : x i= -e)
    (hxp : ∀ k, k≠0 → k≠i → e ≤ x k)
    (hg : 0 ≤ g) (hgA : g ≤ y 0) (hyj : y i= -g)
    (hyp : ∀ k, k≠0 → k≠i → g ≤ y k) : 0 ≤ coordinatesDot x y := by
  have ha0 : 0 ≤ x 0 := by linarith only [ha]
  have he0 : 0 ≤ e := ha0.trans he
  apply Finset.sum_nonneg
  intro k _
  by_cases hk:k=0
  · subst k; exact mul_nonneg ha0 (hg.trans hgA)
  · by_cases hk':k=i
    · subst k; rw [hxi,hyj]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he0) (neg_nonpos.mpr hg)
    · exact mul_nonneg (he0.trans (hxp k hk hk')) (hg.trans (hyp k hk hk'))

def SevenMinusKeep (y : Fin 6 → ℝ) : Prop :=
  RetainedCorner y ∧
  (y 0 < 0 ∨
    ((∀ k, 0 ≤ y k) ∧ ∀ i, i≠0 →
       y i-(∑ k ∈ others 0 i,y k) ≤ (19/100)*(y 0+Real.sqrt (energy y))) ∨
    (∃ (j : Fin 6) (g : ℝ), j≠0 ∧ 0 ≤ g ∧ g ≤ y 0 ∧ y j= -g ∧
       (∀ k, k≠0 → k≠j → g ≤ y k) ∧
       ∀ i, i≠0 → i≠j →
         let d := y i-(∑ k ∈ xcoreCommon i j,y k)+2*g
         (d ≤ (19/100)*(y 0+Real.sqrt (energy y))+(14/100)*g) ∨
         (d ≤ (23/100)*(y 0+Real.sqrt (energy y))+(17/100)*g ∧ d ≤ 3*g)))

theorem seven_keep_minus_with_core {x y : Fin 6 → ℝ}
    (ex : energy x=1) (hx : SevenXCore x) (hy : SevenMinusKeep y) :
    -(17/200)*Real.sqrt (energy y) ≤ coordinatesDot x y := by
  have nn := Real.sqrt_nonneg (energy y)
  obtain ⟨ha,i,e,hi,he,hxi,hxp,_⟩ := hx
  let hxp' := fun k hk hk' => (hxp k hk hk').1
  obtain ⟨hy',hy0|⟨hyn,hkeep⟩|⟨j,g,hj,hg,hgA,hyj,hyp,hkeep⟩⟩ := hy
  · have hd := seven_keep_minus_negative_first hi ha he hxi hxp' hy' hy0
    linarith only [hd,nn]
  · exact seven_keep_minus_even ex hi ha he hxi hxp' hyn nn (hkeep i hi)
  · by_cases hij:i=j
    · subst j
      have hd := seven_keep_minus_same_negative hi ha he hxi hxp' hg hgA hyj hyp
      linarith only [hd,nn]
    · exact seven_keep_minus_odd_distinct ex hij hi hj ha he hxi hxp hg hgA hyj hyp nn (hkeep i hi hij)

theorem seven_minus_keep_max_even {y : Fin 6 → ℝ} {b : ℝ}
    (hy : RetainedCorner y) (hyn : ∀ k, 0 ≤ y k)
    (hb : ∀ i, i≠0 → y i ≤ b)
    (keep : 2*b+y 0-(∑ k,y k) ≤ (189/1000)*(y 0+Real.sqrt (energy y))) :
    SevenMinusKeep y := by
  refine ⟨hy,Or.inr (Or.inl ⟨hyn,?_⟩)⟩
  intro i hi
  have hs := sum_split_pair y (Ne.symm hi)
  have hn := Real.sqrt_nonneg (energy y)
  linarith only [keep,hs,hb i hi,hyn 0,hn]

theorem seven_minus_keep_max_odd {y : Fin 6 → ℝ} {j : Fin 6} {b g : ℝ}
    (hy : RetainedCorner y) (hj : j≠0) (hg : 0 ≤ g) (hgA : g ≤ y 0) (hyj : y j= -g)
    (hyp : ∀ k, k≠0 → k≠j → g ≤ y k)
    (hb : ∀ i, i≠0 → i≠j → y i ≤ b)
    (keep : let d := 2*b+y 0+g-(∑ k,y k); let n := Real.sqrt (energy y)
       (d ≤ (189/1000)*(y 0+n)+(14/100)*g) ∨
       (d ≤ (23/100)*(y 0+n)+(17/100)*g ∧ b ≤ 4*g)) :
    SevenMinusKeep y := by
  refine ⟨hy,Or.inr (Or.inr ⟨j,g,hj,hg,hgA,hyj,hyp,?_⟩)⟩
  intro i hi hij
  let D := others i j
  let T := xcoreCommon i j
  have h0D : (0:Fin 6) ∈ D := mem_others.mpr ⟨Ne.symm hj,Ne.symm hi⟩
  have ht := Finset.sum_erase_add D y h0D
  change (∑ k ∈ T,y k)+y 0=∑ k ∈ D,y k at ht
  have hs := sum_split_pair y hij
  change (∑ k,y k)=(∑ k ∈ D,y k)+y i+y j at hs
  have hdiff : y i-(∑ k ∈ T,y k)+2*g ≤ 2*b+y 0+g-(∑ k,y k) := by
    linarith only [hs,ht,hyj,hb i hi hij]
  have hn := Real.sqrt_nonneg (energy y)
  rcases keep with h|⟨h,hg'⟩
  · left
    linarith only [hdiff,h,hgA,hg,hn]
  · right
    refine ⟨hdiff.trans h,?_⟩
    have hTc : T.card=3 := by
      change (D.erase 0).card=3
      rw [Finset.card_erase_of_mem h0D,show D.card=4 from others_card hij]
    have hY : (∑ k ∈ T,g) ≤ ∑ k ∈ T,y k := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_erase.mp hk
      exact hyp k hk'.1 (mem_others.mp hk'.2).1
    simp only [Finset.sum_const,nsmul_eq_mul,hTc,Nat.cast_ofNat] at hY
    linarith only [hY,hb i hi hij,hg']

#print axioms xcore_keep_weak_scalar
#print axioms xcore_keep_strong_scalar
#print axioms seven_keep_minus_odd_distinct
#print axioms seven_keep_minus_even
#print axioms seven_keep_minus_negative_first
#print axioms seven_keep_minus_same_negative
#print axioms seven_keep_minus_with_core
#print axioms seven_minus_keep_max_even
#print axioms seven_minus_keep_max_odd
end OSP.Borsuk
