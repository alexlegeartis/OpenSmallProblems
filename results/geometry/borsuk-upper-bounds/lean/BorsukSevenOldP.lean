import BorsukSevenOldQ
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_transfer_baseline {x y : Fin 6 → ℝ} {j : Fin 6} {a g : ℝ}
    (hx : ∀ i ∈ tails j, a ≤ |x i|) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hmatch : 0 < g → ∃ i ∈ tails j, 0 ≤ x i*y i ∧ g ≤ |y i|) :
    -a*(∑ i ∈ tails j, |y i|) - (∑ i ∈ tails j,(|x i|-a)*|y i|) + 2*a*g ≤
      ∑ i ∈ tails j,x i*y i := by
  classical
  have h0 (i : Fin 6) : 0 ≤ x i*y i+|x i| * |y i| := by
    rw [← abs_mul]
    linarith only [neg_abs_le (x i*y i)]
  have h2 : 2*a*g ≤ ∑ i ∈ tails j,(x i*y i+|x i| * |y i|) := by
    by_cases hg' : g=0
    · rw [hg',mul_zero]; exact Finset.sum_nonneg fun i _ => h0 i
    · obtain ⟨i,hi,hp,hy⟩ := hmatch (lt_of_le_of_ne hg (Ne.symm hg'))
      have hxy : |x i| * |y i| = x i*y i := by rw [← abs_mul,abs_of_nonneg hp]
      have hh := mul_le_mul (hx i hi) hy hg (abs_nonneg _)
      have hI := Finset.single_le_sum (fun k _ => h0 k) hi
      nlinarith only [hh,hI,hxy]
  have hS : (∑ i ∈ tails j,|x i| * |y i|)=
      a*(∑ i ∈ tails j,|y i|)+(∑ i ∈ tails j,(|x i|-a)*|y i|) := by
    calc
      _ = ∑ i ∈ tails j,(a*|y i|+(|x i|-a)*|y i|) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_add_distrib] at h2
  linarith only [hS,h2]

theorem seven_transfer_match {x y : Fin 6 → ℝ} {j : Fin 6} {s a g : ℝ}
    (hs : s^2=1) (hx : SixShiftAxes j (s*x j) a x) (hyj : 0 < s*y j)
    (hxpar : 0 < a → (∏ i,coordSign x i) = -1)
    (hypar : 0 < g → (∏ i,coordSign y i) = -1)
    (hymin : ∀ i ∈ tails j,g ≤ |y i|) (hg : 0 ≤ g) :
    -a*(∑ i ∈ tails j, |y i|) - (∑ i ∈ tails j,(|x i|-a)*|y i|) + 2*a*g ≤
      ∑ i ∈ tails j,x i*y i := by
  by_cases ha : a=0
  · rw [ha]
    simpa only [neg_zero,mul_zero,zero_mul,zero_add,zero_sub,sub_zero,add_zero] using
      (show -(∑ i ∈ tails j,|x i| * |y i|) ≤ ∑ i ∈ tails j,x i*y i from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact neg_abs_le _)
  · have ha' := lt_of_le_of_ne hx.1 (Ne.symm ha)
    apply seven_transfer_baseline hx.2.1 hx.1 hg
    intro hg'
    have hX : 0 < s*x j := by linarith only [shift_axis_nonneg hx,ha']
    obtain ⟨i,hi,hm⟩ := same_axis_positive_parity_agrees hs hX hyj ((hxpar ha').trans (hypar hg').symm)
    exact ⟨i,hi,hm,hymin i hi⟩

theorem seven_old_P_moved_first_pair {x y : Fin 6 → ℝ} {a T g A : ℝ}
    (hx : SixShiftAxes (0:Fin 6) (-x 0) a x) (hy0 : y 0= -A)
    (hA : 117/100 ≤ A) (hy : SevenYData A T g (Real.sqrt (energy y)))
    (hxpar : 0<a → (∏ i,coordSign x i) = -1)
    (hypar : 0<g → (∏ i,coordSign y i) = -1)
    (hymin : ∀ i ∈ tails 0,g ≤ |y i|) (hymax : ∀ i ∈ tails 0,|y i| ≤ 1)
    (hyw : (∑ i ∈ tails 0,|y i|)=1+T+3*g) :
    0 ≤ coordinatesDot x y := by
  let P := ∑ i ∈ tails 0,(|x i|-a)
  have hP : 0 ≤ P := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hx.2.1 i hi)
  have hb : 2*a+P ≤ -x 0 := hx.2.2
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hs : (-1:ℝ)^2=1 := by norm_num
  have hx' : SixShiftAxes (0:Fin 6) ((-1:ℝ)*x 0) a x := by simpa only [neg_one_mul] using hx
  have hT := seven_transfer_match hs hx' (by rw [hy0,neg_one_mul,neg_neg]; linarith only [hA])
    hxpar hypar hymin hy.g0
  rw [hyw] at hT
  have hU : (∑ i ∈ tails 0,(|x i|-a)*|y i|) ≤ P := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hymax i hi) (sub_nonneg.mpr (hx.2.1 i hi))
  have hp := mul_le_mul_of_nonneg_right hb hA0
  have hT' := (seven_moved_first_quadratic hy hA).2.2
  have hh := mul_le_mul_of_nonneg_left hT'.le hx.1
  have hh' := mul_le_mul_of_nonneg_left hA hx.1
  have hPa := mul_le_mul_of_nonneg_left (show 1 ≤ A by linarith only [hA]) hP
  have hd := six_dot_split (j:=(0:Fin 6)) (x:=x) (y:=y) hs
  rw [hy0,neg_one_mul,neg_one_mul,neg_neg] at hd
  nlinarith only [hb,hT,hU,hp,hh,hh',hPa,hd]

theorem seven_old_P_moved_tail_pair {x y : Fin 6 → ℝ} {j : Fin 6} {s a T g A : ℝ}
    (hj : j≠0) (hs : s^2=1) (hx : SixShiftAxes j (s*x j) a x)
    (hy0 : y 0= -A) (hyj : s*y j=1)
    (hA : A ≤ 117/100) (hy : SevenYData A T g (Real.sqrt (energy y)))
    (hxpar : 0<a → (∏ i,coordSign x i) = -1)
    (hypar : 0<g → (∏ i,coordSign y i) = -1)
    (hymin : ∀ i ∈ tails j,g ≤ |y i|) (hymax : ∀ i ∈ others 0 j,|y i| ≤ 1)
    (hyw : (∑ i ∈ others 0 j,|y i|)=T+3*g) :
    -(17/200)*Real.sqrt (energy x)*Real.sqrt (energy y) ≤ coordinatesDot x y := by
  let D := others (0:Fin 6) j
  let P := ∑ i ∈ tails j,(|x i|-a)
  let p := |x 0|-a
  let B := s*x j
  let nx := Real.sqrt (energy x)
  let ny := Real.sqrt (energy y)
  let L := max (A-1) 0
  have hA0 := hy.g0.trans hy.gA
  have hP : 0 ≤ P := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hx.2.1 i hi)
  have h0t : (0:Fin 6) ∈ tails j := by simp [tails,Ne.symm hj]
  have hp0 : 0 ≤ p := sub_nonneg.mpr (hx.2.1 0 h0t)
  have hpP : p ≤ P := Finset.single_le_sum (fun i hi => sub_nonneg.mpr (hx.2.1 i hi)) h0t
  have hB : 2*a+P ≤ B := hx.2.2
  have hB0 : 0 ≤ B := by linarith only [hx.1,hP,hB]
  have hD' : (tails j).erase 0 = D := others_symm j 0
  have hsumy := Finset.sum_erase_add (tails j) (fun i => |y i|) h0t
  rw [hD',hyw,hy0,abs_neg,abs_of_nonneg hA0] at hsumy
  have hsumx := Finset.sum_erase_add (tails j) (fun i => |x i|-a) h0t
  rw [hD'] at hsumx
  change (∑ i ∈ D,(|x i|-a))+p=P at hsumx
  have hsumxy := Finset.sum_erase_add (tails j) (fun i => (|x i|-a)*|y i|) h0t
  rw [hD',hy0,abs_neg,abs_of_nonneg hA0] at hsumxy
  have hU : (∑ i ∈ D,(|x i|-a)*|y i|) ≤ ∑ i ∈ D,(|x i|-a) := by
    apply Finset.sum_le_sum
    intro i hi
    have hit : i ∈ tails j := by simp [tails,(mem_others.mp hi).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hymax i hi)
      (sub_nonneg.mpr (hx.2.1 i hit))
  have hL : A-1 ≤ L := le_max_left _ _
  have hU' := mul_le_mul_of_nonneg_left hL hp0
  have hD0 := seven_transfer_match hs hx (by rw [hyj]; norm_num) hxpar hypar hymin hy.g0
  rw [← hsumy] at hD0
  change -a*(T+3*g+A)-(∑ i ∈ tails j,(|x i|-a)*|y i|)+2*a*g ≤ _ at hD0
  have hdot := six_dot_split (j:=j) (x:=x) (y:=y) hs
  rw [hyj,mul_one] at hdot
  have hbase : -(86/1000)*a-L*p ≤ coordinatesDot x y := by
    have hT := mul_le_mul_of_nonneg_right (seven_moved_tail_p_intercept hy hA) hx.1
    change (∑ i ∈ D,(|x i|-a)*|y i|)+p*A=∑ i ∈ tails j,(|x i|-a)*|y i| at hsumxy
    nlinarith only [hT,hD0,hdot,hsumxy,hsumx,hU,hU',hB]
  have hQ := sum_split_pair (fun k => (x k)^2) (Ne.symm hj)
  change energy x=(∑ i ∈ D,(x i)^2)+(x 0)^2+(x j)^2 at hQ
  have hxpow : (x j)^2=B^2 := by dsimp [B]; rw [mul_pow,hs,one_mul]
  have hx0pow : (x 0)^2=(a+p)^2 := by dsimp [p]; rw [show a+(|x 0|-a)=|x 0| by ring,sq_abs]
  rw [hxpow,hx0pow] at hQ
  have hz : 0 ≤ (∑ i ∈ D,(x i)^2) := by positivity
  have hex : 0 ≤ energy x := by nlinarith only [hQ,hz,sq_nonneg B,sq_nonneg (a+p)]
  have hnx := Real.sq_sqrt hex
  change nx^2=energy x at hnx
  have hnx0 : 0 ≤ nx := Real.sqrt_nonneg _
  have hny0 : 0 ≤ ny := Real.sqrt_nonneg _
  have hnxB : B ≤ nx := by nlinarith only [hQ,hnx,hz,hnx0,hB0,sq_nonneg (a+p)]
  have hny1 : 1 ≤ ny := hy.n1
  by_cases hh : A ≤ 1
  · have hL0 : L=0 := max_eq_right (sub_nonpos.mpr hh)
    rw [hL0,zero_mul,sub_zero] at hbase
    have hX : 2*a ≤ nx := by linarith only [hnxB,hB,hP]
    have hXY := mul_le_mul hX hny1 (by norm_num : 0 ≤ (1:ℝ)) hnx0
    change -(17/200)*nx*ny ≤ _
    nlinarith only [hXY,hbase,hx.1]
  · have hl : L≤17/100 := max_le (by linarith only [hA]) (by norm_num)
    have hl' := mul_le_mul_of_nonneg_right hl hp0
    have hY : Real.sqrt 2 ≤ ny := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hny0).mp
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) (le_of_not_ge hh) 2
      change 2 ≤ (Real.sqrt (energy y))^2
      nlinarith only [hy.normA,h,sq_nonneg g]
    have hnxY : B+(a+p) ≤ nx*Real.sqrt 2 := by
      apply (sq_le_sq₀ (by linarith only [hB0,hx.1,hp0]) (mul_nonneg hnx0 (Real.sqrt_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      nlinarith only [hQ,hnx,hz,sq_nonneg (B-(a+p))]
    have hXY := mul_le_mul_of_nonneg_left hY hnx0
    change -(17/200)*nx*ny ≤ _
    nlinarith only [hXY,hnxY,hbase,hB,hpP,hl',hx.1]

#print axioms seven_transfer_match
#print axioms seven_old_P_moved_first_pair
#print axioms seven_old_P_moved_tail_pair
end OSP.Borsuk
