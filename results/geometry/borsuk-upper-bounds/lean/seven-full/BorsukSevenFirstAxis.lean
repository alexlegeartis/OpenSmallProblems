import BorsukSevenOldP
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_pair_sum_product {ι : Type*} (D : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i∈D, 0≤p i) (hq : ∀ i∈D, 0≤q i) :
    (∑ i ∈ D,p i*q i) ≤ (∑ i ∈ D,p i)*(∑ i ∈ D,q i) := by
  classical
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.single_le_sum hq hi) (hp i hi)

theorem seven_product_align_max {ι : Type*} (D : Finset ι) {p q : ι → ℝ} {i j : ι}
    (hi : i∈D) (hj : j∈D)
    (hp : ∀ k∈D, 0≤p k ∧ p k≤p i) (hq : ∀ k∈D, 0≤q k ∧ q k≤q j) :
    (∑ k ∈ D,p k*q k) ≤ p i*q j+((∑ k ∈ D,p k)-p i)*((∑ k ∈ D,q k)-q j) := by
  classical
  by_cases h : i=j
  · subst j
    let S := D.erase i
    have hpq := seven_pair_sum_product S
      (fun k hk => (hp k (Finset.mem_erase.mp hk).2).1)
      (fun k hk => (hq k (Finset.mem_erase.mp hk).2).1)
    have hP := Finset.sum_erase_add D p hi
    have hQ := Finset.sum_erase_add D q hi
    have hR := Finset.sum_erase_add D (fun k => p k*q k) hi
    rw [← hP, ← hQ, ← hR, add_sub_cancel_right,add_sub_cancel_right, add_comm (∑ k ∈ S,p k*q k)]
    exact add_le_add (le_refl _) hpq
  · let E := D.erase i
    let S := E.erase j
    have hj' : j∈E := Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩
    have hP := Finset.sum_erase_add D p hi
    have hQ := Finset.sum_erase_add D q hi
    have hR := Finset.sum_erase_add D (fun k => p k*q k) hi
    have hPe := Finset.sum_erase_add E p hj'
    have hQe := Finset.sum_erase_add E q hj'
    have hRe := Finset.sum_erase_add E (fun k => p k*q k) hj'
    have hpS (k : ι) (hk : k∈S) : 0≤p k :=
      (hp k ((Finset.mem_erase.mp ((Finset.mem_erase.mp hk).2)).2)).1
    have hqS (k : ι) (hk : k∈S) : 0≤q k :=
      (hq k ((Finset.mem_erase.mp ((Finset.mem_erase.mp hk).2)).2)).1
    have hpe : 0≤∑ k∈S,p k := Finset.sum_nonneg hpS
    have hqe : 0≤∑ k∈S,q k := Finset.sum_nonneg hqS
    have hbound := seven_pair_sum_product S hpS hqS
    have hM := mul_nonneg (sub_nonneg.mpr (hp j hj).2) (sub_nonneg.mpr (hq i hi).2)
    have h1 := mul_nonneg hpe (hq i hi).1
    have h2 := mul_nonneg hqe (hp j hj).1
    rw [← hP, ← hQ, ← hR,← hPe,← hQe,← hRe]
    nlinarith only [hM,h1,h2,hbound]

theorem seven_first_moved_pair {x y : Fin 6 → ℝ} {i j : Fin 6} {A A' T T' g g' : ℝ}
    (hi : i∈tails 0) (hj : j∈tails 0) (hix : |x i|=1) (hjy : |y j|=1)
    (hx0 : x 0 = -A) (hy0 : y 0= -A') (hA : 117/100 ≤ A) (hA' : 117/100 ≤ A')
    (hx : SevenYData A T g (Real.sqrt (energy x)))
    (hy : SevenYData A' T' g' (Real.sqrt (energy y)))
    (hxlim : ∀ k∈tails 0, g≤|x k| ∧ |x k|≤1) (hylim : ∀ k∈tails 0, g'≤|y k| ∧ |y k|≤1)
    (hTx : (∑ k∈tails 0,|x k|)=1+T+3*g) (hTy : (∑ k∈tails 0,|y k|)=1+T'+3*g')
    (hxpar : 0<g → (∏ k,coordSign x k) = -1) (hypar : 0<g' → (∏ k,coordSign y k) = -1) :
    0 < coordinatesDot x y := by
  let D := tails (0:Fin 6)
  let p k := |x k|-g
  let q k := |y k|-g'
  have Hx (k : Fin 6) (hk : k∈D) : 0≤p k ∧ p k≤p i := by
    dsimp [p]; rw [hix]; exact ⟨sub_nonneg.mpr (hxlim k hk).1,sub_le_sub_right (hxlim k hk).2 _⟩
  have Hy (k : Fin 6) (hk : k∈D) : 0≤q k ∧ q k≤q j := by
    dsimp [q]; rw [hjy]; exact ⟨sub_nonneg.mpr (hylim k hk).1,sub_le_sub_right (hylim k hk).2 _⟩
  have hP : (∑ k∈D,p k)=1+T-2*g := by simp [D,p,Finset.sum_sub_distrib,tails_card,nsmul_eq_mul,hTx]; ring
  have hQ : (∑ k∈D,q k)=1+T'-2*g' := by simp [D,q,Finset.sum_sub_distrib,tails_card,nsmul_eq_mul,hTy]; ring
  have hpq := seven_product_align_max D hi hj Hx Hy
  rw [hP,hQ] at hpq
  change (∑ k∈D,(|x k|-g)*(|y k|-g')) ≤ (|x i|-g)*(|y j|-g')+
      (1+T-2*g-(|x i|-g))*(1+T'-2*g'-(|y j|-g')) at hpq
  rw [hix,hjy] at hpq
  change (∑ k∈D,p k*q k) ≤ _ at hpq
  have hrest : (∑ k ∈ D,(|x k|-g)*|y k|) = (∑ k∈D,p k*q k)+g'*(1+T-2*g) := by
    calc
      _ = ∑ k∈D,(p k*q k+g'*p k) := Finset.sum_congr rfl fun k _ => by dsimp [p,q]; ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hP]
  have hs : (-1:ℝ)^2=1 := by norm_num
  have hbase : -(1+T*T'+g*g') ≤ ∑ k∈D,x k*y k := by
    by_cases hg : g=0
    · have h : -(∑ k∈D,|x k| * |y k|) ≤ ∑ k∈D,x k*y k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun k _ => by rw [← abs_mul]; exact neg_abs_le _
      rw [hg] at hrest hpq
      simp only [sub_zero] at hrest
      rw [hg,zero_mul,add_zero]
      nlinarith only [h,hrest,hpq]
    · have hn : 0<g := lt_of_le_of_ne hx.g0 (Ne.symm hg)
      have ha : 0<(-1:ℝ)*x 0 := by rw [hx0,neg_one_mul,neg_neg]; linarith only [hA]
      have hb : 0<(-1:ℝ)*y 0 := by rw [hy0,neg_one_mul,neg_neg]; linarith only [hA']
      have h := seven_transfer_baseline (j:=(0:Fin 6)) (x:=x) (y:=y)
        (fun k hk => (hxlim k hk).1) hx.g0 hy.g0 (fun hg' => by
          obtain ⟨m,hm,hm'⟩ := same_axis_positive_parity_agrees hs ha hb ((hxpar hn).trans (hypar hg').symm)
          exact ⟨m,hm,hm',(hylim m hm).1⟩)
      change -g*(∑ k∈D,|y k|)-(∑ k∈D,(|x k|-g)*|y k|)+2*g*g' ≤ ∑ k∈D,x k*y k at h
      rw [show (∑ k∈D,|y k|)=1+T'+3*g' from hTy,hrest] at h
      nlinarith only [hpq,h]
  have hxx := (seven_moved_first_quadratic hx hA).1
  have hyy := (seven_moved_first_quadratic hy hA').1
  have hT : T*T'+g*g'<303/1000 := by nlinarith only [hxx,hyy,sq_nonneg (T-T'),sq_nonneg (g-g')]
  have hh := mul_le_mul hA hA' (by norm_num : 0 ≤ (117/100:ℝ)) (by linarith only [hA])
  have hd := six_dot_split (j:=(0:Fin 6)) (x:=x) (y:=y) hs
  rw [hx0,hy0,neg_one_mul,neg_one_mul,neg_neg,neg_neg] at hd
  nlinarith only [hbase,hT,hh,hd]

#print axioms seven_product_align_max
#print axioms seven_first_moved_pair
end OSP.Borsuk
