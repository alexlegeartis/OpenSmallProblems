import BorsukSevenXCoreData
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def xcoreCommon (i j : Fin 6) : Finset (Fin 6) := (others i j).erase 0

theorem energy_bound_for_core {x : Fin 6 → ℝ} {i : Fin 6} {e : ℝ}
    (ex : energy x=1) (hi : i≠0) (he : 0 ≤ e) (hxi : x i= -e)
    (hx : ∀ k, k≠0 → k≠i → e ≤ x k) : (x 0)^2+5*e^2 ≤ 1 := by
  let T := tails (0:Fin 6)
  have hh : (∑ k ∈ T,e^2) ≤ ∑ k ∈ T,(x k)^2 := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases h:k=i
    · subst k
      rw [hxi,neg_sq]
    · exact pow_le_pow_left₀ he (hx _ (Finset.mem_erase.mp hk).1 h) 2
  simp only [Finset.sum_const,nsmul_eq_mul,show T.card=5 from tails_card 0,Nat.cast_ofNat] at hh
  have hs := Finset.sum_erase_add Finset.univ (fun k => (x k)^2) (Finset.mem_univ (0:Fin 6))
  change (∑ k ∈ T,(x k)^2)+(x 0)^2=energy x at hs
  linarith only [hs,ex,hh]

theorem xcore_data_three {x : Fin 6 → ℝ} {i j : Fin 6} {e : ℝ}
    (ex : energy x=1) (hij : i≠j) (hi : i≠0) (hj : j≠0)
    (hx0 : 0 ≤ x 0) (he : 0 ≤ e) (hxi : x i= -e)
    (h : ∀ k, k≠0 → k≠i → e ≤ x k ∧ x k ≤ 84/125) :
    ∃ v, XCoreScalar (x 0) e (x j) v ∧ 2*e+v ≤ ∑ k ∈ xcoreCommon i j,x k := by
  let D := others i j
  let T := xcoreCommon i j
  have h0D : (0:Fin 6) ∈ D := mem_others.mpr ⟨Ne.symm hj,Ne.symm hi⟩
  have hTc : T.card=3 := by
    change (D.erase 0).card=3
    rw [Finset.card_erase_of_mem h0D,show D.card=4 from others_card hij]
  have ht (k : Fin 6) (hk : k ∈ T) : e ≤ x k := by
    have hh := Finset.mem_erase.mp hk
    exact (h k hh.1 (mem_others.mp hh.2).2).1
  have hsq : (∑ k ∈ T,(x k)^2)=1-(x 0)^2-(x j)^2-e^2 := by
    have hs := sum_split_pair (fun k => (x k)^2) hij
    have ha := Finset.sum_erase_add D (fun k => (x k)^2) h0D
    change (∑ k ∈ T,(x k)^2)+(x 0)^2=∑ k ∈ D,(x k)^2 at ha
    change energy x=(∑ k ∈ D,(x k)^2)+(x i)^2+(x j)^2 at hs
    rw [ex,hxi] at hs
    nlinarith only [hs,ha]
  have hE3 : 3*e^2 ≤ ∑ k ∈ T,(x k)^2 := by
    have hs : (∑ k ∈ T,e^2) ≤ ∑ k ∈ T,(x k)^2 :=
      Finset.sum_le_sum (fun k hk => pow_le_pow_left₀ he (ht k hk) 2)
    simpa [Finset.sum_const,nsmul_eq_mul,hTc] using hs
  let v := Real.sqrt (1-(x 0)^2-(x j)^2-3*e^2)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hvS : v^2=1-(x 0)^2-(x j)^2-3*e^2 := Real.sq_sqrt (by nlinarith only [hsq,hE3,sq_nonneg e])
  have hvE : e ≤ v := by nlinarith only [hsq,hE3,hv0,hvS,he]
  have hY := h j hj (Ne.symm hij)
  refine ⟨v,⟨hx0,he,he.trans hY.1,hY.2,hvE,by linarith only [hvS]⟩,?_⟩
  let P := ∑ k ∈ T,(x k-e)
  have hd (k : Fin 6) (hk : k ∈ T) : 0 ≤ x k-e := sub_nonneg.mpr (ht k hk)
  have hP : 0 ≤ P := Finset.sum_nonneg hd
  have hQ := Finset.sum_sq_le_sq_sum_of_nonneg hd
  have hR : (∑ k ∈ T,(x k)^2) = (∑ k ∈ T,(x k-e)^2)+2*e*P+3*e^2 := by
    calc
      _ = ∑ k ∈ T,((x k-e)^2+(2*e)*(x k-e)+e^2) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hTc,P]
  have hPSq : v^2 ≤ (P+e)^2 := by nlinarith only [hsq,hvS,hR,hQ]
  have hvP : v ≤ P+e := by nlinarith only [hPSq,hv0,add_nonneg hP he]
  have hsum : P=(∑ k ∈ T,x k)-3*e := by simp [P,Finset.sum_sub_distrib,hTc,nsmul_eq_mul]
  change 2*e+v ≤ ∑ k ∈ T,x k
  linarith only [hvP,hsum]

theorem seven_core_core_unit {x y : Fin 6 → ℝ}
    (ex : energy x=1) (ey : energy y=1) (hx : SevenXCore x) (hy : SevenXCore y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨ha,i,e,hi,he,hxi,hpx,_⟩ := hx
  obtain ⟨hb,j,f,hj,hf,hyj,hpy,_⟩ := hy
  have hEn : 0 ≤ e := by linarith only [ha,he]
  have hFn : 0 ≤ f := by linarith only [hb,hf]
  have haN : 0 ≤ x 0 := by linarith only [ha]
  have hbN : 0 ≤ y 0 := by linarith only [hb]
  by_cases hij:i=j
  · subst j
    have h' : 0 ≤ coordinatesDot x y := by
      apply Finset.sum_nonneg
      intro k _
      by_cases h0:k=0
      · subst k; exact mul_nonneg haN hbN
      · by_cases hk:k=i
        · subst k; rw [hxi,hyj]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hEn) (neg_nonpos.mpr hFn)
        · exact mul_nonneg (hEn.trans (hpx k h0 hk).1) (hFn.trans (hpy k h0 hk).1)
    linarith only [h']
  · obtain ⟨v,hX,hXV⟩ := xcore_data_three ex hij hi hj haN hEn hxi hpx
    obtain ⟨s,hY,hYV⟩ := xcore_data_three ey (Ne.symm hij) hj hi hbN hFn hyj hpy
    have hsym : xcoreCommon j i=xcoreCommon i j := by unfold xcoreCommon; rw [others_symm]
    rw [hsym] at hYV
    have hxE := energy_bound_for_core ex hi hEn hxi (fun k hk hs => (hpx k hk hs).1)
    have hyE := energy_bound_for_core ey hj hFn hyj (fun k hk hs => (hpy k hk hs).1)
    have haU : x 0 ≤ 40825/100000 := by
      have h := pow_le_pow_left₀ haN he 2
      nlinarith only [h,hxE,haN]
    have hbU : y 0 ≤ 40825/100000 := by
      have h := pow_le_pow_left₀ hbN hf 2
      nlinarith only [h,hyE,hbN]
    have heU : e ≤ 44722/100000 := by nlinarith only [hxE,sq_nonneg (x 0),hEn]
    have hfU : f ≤ 44722/100000 := by nlinarith only [hyE,sq_nonneg (y 0),hFn]
    have hc := certified_xcore_pair hX hY (by linarith only [ha]) haU (by linarith only [hb]) hbU
      (by linarith only [ha,he]) heU (by linarith only [hb,hf]) hfU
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
    have hp : (∑ k ∈ T,(f*x k+e*y k-e*f)) ≤ ∑ k ∈ T,x k*y k := by
      apply Finset.sum_le_sum
      intro k hk
      have hh := Finset.mem_erase.mp hk
      have hk' := mem_others.mp hh.2
      have h1 := sub_nonneg.mpr (hpx k hh.1 hk'.2).1
      have h2 := sub_nonneg.mpr (hpy k hh.1 hk'.1).1
      nlinarith only [mul_nonneg h1 h2]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      show T.card=3 from hTc,Nat.cast_ofNat] at hp
    have hXX := mul_le_mul_of_nonneg_left hXV hFn
    have hYY := mul_le_mul_of_nonneg_left hYV hEn
    change f*(2*e+v) ≤ f*(∑ k ∈ T,x k) at hXX
    change e*(2*f+s) ≤ e*(∑ k ∈ T,y k) at hYY
    nlinarith only [hc,hp,hs,ht,hXX,hYY]

#print axioms seven_core_core_unit
end OSP.Borsuk
