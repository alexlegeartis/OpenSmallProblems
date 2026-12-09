import BorsukSevenMovedScalars
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_four_residual_range {ι : Type*} {D : Finset ι} {v : ι → ℝ} {g T : ℝ}
    (hD : D.card=4) (hg : 0 ≤ g) (hv : ∀ i, i ∈ D → g ≤ v i)
    (hT : (∑ i ∈ D,v i)=T+3*g) :
    g ≤ T ∧ 4*g^2 ≤ (∑ i ∈ D,(v i)^2) ∧ (∑ i ∈ D,(v i)^2) ≤ T^2+3*g^2 := by
  let P := ∑ i ∈ D,(v i-g)
  have hd (i : ι) (hi : i ∈ D) : 0 ≤ v i-g := sub_nonneg.mpr (hv i hi)
  have hP : 0 ≤ P := Finset.sum_nonneg hd
  have hPT : P=T-g := by simp [P,Finset.sum_sub_distrib,hD,nsmul_eq_mul,hT]; ring
  have hL : (∑ i ∈ D,g^2) ≤ ∑ i ∈ D,(v i)^2 :=
    Finset.sum_le_sum fun i hi => pow_le_pow_left₀ hg (hv i hi) 2
  simp only [Finset.sum_const,nsmul_eq_mul,hD,Nat.cast_ofNat] at hL
  have hQ := Finset.sum_sq_le_sq_sum_of_nonneg hd
  change (∑ i ∈ D,(v i-g)^2) ≤ P^2 at hQ
  have hR : (∑ i ∈ D,(v i)^2) = (∑ i ∈ D,(v i-g)^2)+2*g*P+4*g^2 := by
    calc
      _ = ∑ i ∈ D,((v i-g)^2+(2*g)*(v i-g)+g^2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hD,P]
  rw [hPT] at hQ hR
  refine ⟨by linarith only [hPT,hP],hL,?_⟩
  nlinarith only [hR,hQ]

theorem seven_y_of_tail_coordinates {y : Fin 6 → ℝ} {j : Fin 6} {A T g : ℝ}
    (hj : j≠0) (h0 : A= y 0) (h1 : y j=1) (hg : 0 ≤ g) (hgA : g ≤ A) (hAT : 1 ≤ A+T)
    (hv : ∀ i ∈ others 0 j, g ≤ |y i|)
    (hT : (∑ i ∈ others 0 j,|y i|)=T+3*g)
    (htest : let n := Real.sqrt (energy y)
      (g ≤ 1/4 ∧ (189/1000)*(A+n)+(14/100)*g ≤ 1-T) ∨
      (1/4 ≤ g ∧ (23/100)*(A+n)+(17/100)*g ≤ 1-T)) :
    SevenYData A T g (Real.sqrt (energy y)) ∧ (∑ i ∈ others 0 j, (y i)^2) ≤ T^2+3*g^2 := by
  let D := others (0:Fin 6) j
  have hD : D.card=4 := others_card (Ne.symm hj)
  obtain ⟨hgT,hlo,hhi⟩ := seven_four_residual_range hD hg hv hT
  simp only [sq_abs] at hlo hhi
  have hs := sum_split_pair (fun k => (y k)^2) (Ne.symm hj)
  change energy y=(∑ k ∈ D,(y k)^2)+(y 0)^2+(y j)^2 at hs
  rw [← h0,h1] at hs
  have hn : 0 ≤ Real.sqrt (energy y) := Real.sqrt_nonneg _
  have hnn : 0 ≤ energy y := by nlinarith only [hs,hlo,sq_nonneg A,sq_nonneg g]
  have hE := Real.sq_sqrt hnn
  have hA2 := pow_le_pow_left₀ hg hgA 2
  exact ⟨⟨hg,hgT,hgA,hAT,by nlinarith only [hs,hlo,hE,hn,sq_nonneg A,sq_nonneg g],
      by nlinarith only [hE,hs,hA2,hlo],by nlinarith only [hE,hs,hlo],htest⟩,hhi⟩

theorem seven_xaxis_moved_tail_pair {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool} {A T g : ℝ}
    (ex : energy x=1) (hx : SevenXAxis j b x) (hy0 : y 0= -A) (hyj : y j=wordSign b)
    (hy : SevenYData A T g (Real.sqrt (energy y)))
    (hyq : (∑ k ∈ others 0 j, (y k)^2) ≤ T^2+3*g^2) :
    -(17/200)*Real.sqrt (energy y) ≤ coordinatesDot x y := by
  let D := others (0:Fin 6) j
  let E := ∑ k ∈ D,(y k)^2
  let q := Real.sqrt E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2=E := Real.sq_sqrt hE
  have hq3 : q^2 ≤ T^2+3*g^2 := hq2.trans_le hyq
  have hd := seven_moved_tail_cross_X hy hq hq3
  have hB := wordSign_sq b
  have hf := hx.2.1
  have hg := hx.2.2.1
  have hF2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (17/200:ℝ)) hf 2
  have hG2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (84/125:ℝ)) hg 2
  rw [neg_sq] at hF2
  rw [mul_pow,hB,one_mul] at hG2
  have hs := sum_split_pair (fun k => (x k)^2) (Ne.symm hx.1)
  change energy x=(∑ k ∈ D,(x k)^2)+(x 0)^2+(x j)^2 at hs
  have hr : (∑ k ∈ D,(x k)^2) ≤ (736/1000:ℝ)^2 := by nlinarith only [hs,ex,hF2,hG2]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq D x y
  change (∑ k ∈ D,x k*y k)^2 ≤ (∑ k ∈ D,(x k)^2)*E at hC
  have hm := mul_le_mul_of_nonneg_right hr hE
  rw [← hq2] at hm hC
  have hXQ := mul_nonneg (by norm_num : 0 ≤ (736/1000:ℝ)) hq
  have hCS : (∑ k ∈ D,x k*y k)^2 ≤ ((736/1000)*q)^2 := by
    simpa [mul_pow] using hC.trans hm
  have hC' : -((736/1000)*q) ≤ ∑ k ∈ D,x k*y k := (abs_le_of_sq_le_sq' hCS hXQ).1
  have ht := sum_split_pair (fun k => x k*y k) (Ne.symm hx.1)
  change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x 0*y 0+x j*y j at ht
  rw [hy0,hyj,mul_neg,mul_comm (x j) (wordSign b)] at ht
  have hA := mul_le_mul_of_nonneg_right hf (hy.g0.trans hy.gA)
  nlinarith only [hd,hC',hA,hg,ht]

theorem seven_four_residual_product {ι : Type*} {D : Finset ι} {x y : ι → ℝ} {g g' T T' : ℝ}
    (hD : D.card=4) (hg : 0 ≤ g) (hg' : 0 ≤ g')
    (hx : ∀ i ∈ D, g ≤ |x i|) (hy : ∀ i ∈ D, g' ≤ |y i|)
    (hT : (∑ i ∈ D,|x i|)=T+3*g) (hT' : (∑ i ∈ D,|y i|)=T'+3*g') :
    -(T*T'+3*g*g') ≤ ∑ i ∈ D,x i*y i := by
  classical
  let p i := |x i|-g
  let p' i := |y i|-g'
  have hp (i : ι) (hi : i ∈ D) : 0 ≤ p i := sub_nonneg.mpr (hx i hi)
  have hp' (i : ι) (hi : i ∈ D) : 0 ≤ p' i := sub_nonneg.mpr (hy i hi)
  have hP : (∑ i ∈ D,p i)=T-g := by simp [p,Finset.sum_sub_distrib,hD,nsmul_eq_mul,hT]; ring
  have hP' : (∑ i ∈ D,p' i)=T'-g' := by simp [p',Finset.sum_sub_distrib,hD,nsmul_eq_mul,hT']; ring
  have hb : ∑ i ∈ D,p i*p' i ≤ (T-g)*(T'-g') := by
    rw [← hP,← hP',Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.single_le_sum hp' hi) (hp i hi)
  have hh : (∑ i ∈ D,|x i| * |y i|) =
      (∑ i ∈ D,p i*p' i)+g'*(T-g)+g*(T'-g')+4*g*g' := by
    calc
      _ = ∑ i ∈ D,(p i*p' i + g'*p i + g*p' i + 4/4*(g*g')) :=
        Finset.sum_congr rfl fun i _ => by dsimp [p,p']; ring
      _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hD,hP,hP']; ring
  have hsum : -(∑ i ∈ D,|x i| * |y i|) ≤ ∑ i ∈ D,x i*y i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith only [hb,hh,hsum]

theorem seven_same_moved_tail_pair {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    {A T g A' T' g' : ℝ}
    (hj : j≠0)
    (hx0 : x 0= -A) (hy0 : y 0= -A') (hxj : x j=wordSign b) (hyj : y j=wordSign b)
    (hx : SevenYData A T g (Real.sqrt (energy x)))
    (hy : SevenYData A' T' g' (Real.sqrt (energy y)))
    (hxx : ∀ i ∈ others 0 j, g ≤ |x i|) (hyy : ∀ i ∈ others 0 j, g' ≤ |y i|)
    (hTx : (∑ i ∈ others 0 j,|x i|)=T+3*g) (hTy : (∑ i ∈ others 0 j,|y i|)=T'+3*g') :
    0 < coordinatesDot x y := by
  let D := others (0:Fin 6) j
  have hD : D.card=4 := others_card (Ne.symm hj)
  have hb := seven_four_residual_product hD hx.g0 hy.g0 hxx hyy hTx hTy
  have hA := mul_le_mul hx.gA hy.gA hy.g0 (hx.g0.trans hx.gA)
  have hnx := (seven_moved_tail_quadratic hx).1
  have hny := (seven_moved_tail_quadratic hy).1
  have hp : T*T'+2*g*g'<1 := by nlinarith only [hnx,hny,sq_nonneg (T-T'),sq_nonneg (g-g')]
  have hs := sum_split_pair (fun k => x k*y k) (Ne.symm hj)
  change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x 0*y 0+x j*y j at hs
  rw [hx0,hy0,hxj,hyj,neg_mul, mul_neg,neg_neg, ← pow_two,wordSign_sq] at hs
  nlinarith only [hb,hA,hp,hs]

#print axioms seven_four_residual_range
#print axioms seven_y_of_tail_coordinates
#print axioms seven_xaxis_moved_tail_pair
#print axioms seven_four_residual_product
#print axioms seven_same_moved_tail_pair
end OSP.Borsuk
