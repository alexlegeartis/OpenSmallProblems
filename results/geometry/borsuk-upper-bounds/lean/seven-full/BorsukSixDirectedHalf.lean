import BorsukSixDirectedScalar
open scoped BigOperators
namespace OSP.Borsuk

theorem directed_half_nonneg {x y : Fin 5 → ℝ} {i : Fin 5} {e : ℝ}
    (he : 0 ≤ e) (hy : y i = -e) (hb : ∀ k, k ≠ i → e ≤ y k)
    (hx : ∀ k, 0 ≤ x k) (hx' : CornerValid x) :
    0 ≤ coordinatesDot x y := by
  let T := (Finset.univ : Finset (Fin 5)).erase i
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) x (Finset.mem_univ i)
  have hsum' := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) (fun k => x k*y k) (Finset.mem_univ i)
  change (∑ k ∈ T,x k)+x i=∑ k,x k at hsum
  change (∑ k ∈ T,x k*y k)+x i*y i=coordinatesDot x y at hsum'
  have hh := hx'.2 i
  rw [abs_of_nonneg (hx i)] at hh
  have hP : x i ≤ ∑ k ∈ T,x k := by linarith only [hsum,hh]
  have heP := mul_le_mul_of_nonneg_left hP he
  have ht : (∑ k ∈ T,e*x k) ≤ ∑ k ∈ T,x k*y k := by
    apply Finset.sum_le_sum
    intro k hk
    rw [mul_comm e]
    exact mul_le_mul_of_nonneg_left (hb k (Finset.mem_erase.mp hk).1) (hx k)
  rw [← Finset.mul_sum] at ht
  rw [hy] at hsum'
  nlinarith only [heP,ht,hsum']

theorem directed_half_scaled {x y : Fin 5 → ℝ} {i j : Fin 5} {e : ℝ}
    (hij : i ≠ j) (hx : LowerHalf (547/500) x) (hxj : x j = -1)
    (he : 0 ≤ e) (he' : e ≤ 81/250) (hyi : y i = -e) (ey : energy y=1)
    (hy : ∀ k, k ≠ i → e ≤ y k ∧ y k ≤ 7/10) :
    -(77/1000:ℝ)*Real.sqrt (energy x) ≤ coordinatesDot x y := by
  let T := others i j
  let P := ∑ k ∈ T,(x k-1)
  have hT : T.card=3 := others_card hij
  have hxpos (k : Fin 5) (hk : k ≠ j) : 1 ≤ x k := by
    linarith only [hx.1 k j hk,hxj]
  have hb := hxpos i hij
  have hry := (hy j (Ne.symm hij)).2
  have hry0 := he.trans (hy j (Ne.symm hij)).1
  have hY : (∑ k ∈ T,(y k)^2)=1-(y j)^2-e^2 := by
    have hs := sum_split_pair (fun k => (y k)^2) hij
    change energy y=(∑ k ∈ T,(y k)^2)+(y i)^2+(y j)^2 at hs
    rw [ey,hyi] at hs
    nlinarith only [hs]
  have hsumY := mid_three_lower T hT he he' hry0 hry
    (fun k hk => (hy k (mem_others.mp hk).2).1) hY
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (hxpos k (mem_others.mp hk).1))
  have hP' : P=(∑ k ∈ T,x k)-3 := by simp [P,Finset.sum_sub_distrib,hT]
  have hPx : (547/500:ℝ)*x i-2 ≤ P := by
    have hs := sum_split_pair x hij
    change _ = (∑ k ∈ T,x k)+x i+x j at hs
    have hh := hx.2 i
    rw [abs_of_nonneg (by linarith only [hb])] at hh
    linarith only [hP',hs,hh,hxj]
  have hPell : x i-min (x i) ell6 ≤ P := by
    rcases le_total (x i) ell6 with h|h
    · simpa [min_eq_left h] using hP0
    · rw [min_eq_right h]
      norm_num [ell6] at h ⊢
      linarith only [h,hPx]
  have hdot : 2*e+midChord e-7/10-e*min (x i) ell6 ≤ coordinatesDot x y := by
    have hs := sum_split_pair (fun k => x k*y k) hij
    change coordinatesDot x y=(∑ k ∈ T,x k*y k)+x i*y i+x j*y j at hs
    rw [hxj,hyi,neg_one_mul,mul_neg] at hs
    have hl : (∑ k ∈ T,(y k+e*(x k-1))) ≤ ∑ k ∈ T,x k*y k := by
      apply Finset.sum_le_sum
      intro k hk
      have h := mul_nonneg (sub_nonneg.mpr (hxpos k (mem_others.mp hk).1))
        (sub_nonneg.mpr (hy k (mem_others.mp hk).2).1)
      nlinarith only [h]
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at hl
    change (∑ k ∈ T,y k)+e*P ≤ _ at hl
    have hp := mul_le_mul_of_nonneg_left hPell he
    nlinarith only [hs,hl,hp,hsumY,hry]
  have hEx : (x i)^2+4 ≤ energy x := by
    have hs := sum_split_pair (fun k => (x k)^2) hij
    change energy x=(∑ k ∈ T,(x k)^2)+(x i)^2+(x j)^2 at hs
    rw [hxj] at hs
    have ht : (∑ _ ∈ T,(1:ℝ)) ≤ ∑ k ∈ T,(x k)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      nlinarith only [hxpos k (mem_others.mp hk).1,sq_nonneg (x k-1)]
    simp [hT] at ht
    linarith only [ht,hs]
  exact mid_mixed_lower_scalar he he' hb hdot hEx

theorem directed_half_unit {x y : Fin 5 → ℝ} {i : Fin 5} {e : ℝ}
    (hx : LowerHalf (547/500) x) (ex : energy x=1) (ey : energy y=1)
    (he : 0 ≤ e) (he' : e ≤ 81/250) (hyi : y i = -e)
    (hy : ∀ k, k ≠ i → e ≤ y k ∧ y k ≤ 7/10) :
    -(77/1000:ℝ) ≤ coordinatesDot x y := by
  have hc := lower_half_corner (by norm_num) hx
  by_cases hx0 : ∀ k, 0 ≤ x k
  · have hh := directed_half_nonneg he hyi (fun k hk => (hy k hk).1) hx0 hc
    linarith only [hh]
  · push Not at hx0
    obtain ⟨j,hj⟩ := hx0
    by_cases hji : j=i
    · subst j
      have hN : 0 ≤ coordinatesDot x y := by
        apply Finset.sum_nonneg
        intro k _
        by_cases hk : k=i
        · subst k
          exact mul_nonneg_of_nonpos_of_nonpos hj.le (by linarith only [hyi,he])
        · exact mul_nonneg (by linarith only [hj,hx.1 k i hk]) (he.trans (hy k hk).1)
      linarith only [hN]
    · let a := (-x j)⁻¹
      have ha : 0 < a := inv_pos.mpr (neg_pos.mpr hj)
      have hax : a*x j = -1 := by
        dsimp [a]
        rw [inv_neg,neg_mul,inv_mul_cancel₀ hj.ne]
      have h := directed_half_scaled (Ne.symm hji) (lower_half_scaling hx ha.le) hax he he' hyi ey hy
      have hd := dot_scaling_five (a:=a) (b:=1) x y
      simp only [one_mul,mul_one] at hd
      rw [hd,energy_scaling_five,ex,mul_one,Real.sqrt_sq ha.le] at h
      rw [mul_comm (-(77/1000:ℝ))] at h
      exact le_of_mul_le_mul_left h ha

#print axioms directed_half_unit
end OSP.Borsuk
