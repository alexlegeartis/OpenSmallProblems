import BorsukSevenSmall
open scoped BigOperators
namespace OSP.Borsuk

theorem retain_six_balance {y : Fin 6 → ℝ} (hy : RetainedCorner y) {i j : Fin 6}
    (hij : i ≠ j) (hj : y j < 0) :
    2*(-y j) ≤ (∑ k ∈ others i j,y k)-y i := by
  have h := hy.2 j hj i hij
  rw [others_symm j i] at h
  norm_num [blockHalf] at h
  linarith only [h]

theorem unit_axis_dom_nonneg_new {u y : Fin 6 → ℝ} (eu : energy u=1)
    (hu : ∀ k, 0 ≤ u k) (hu0 : ∀ k, |u k| ≤ u 0)
    (hy : CornerValid y) (hy0 : -(17/200:ℝ) ≤ y 0) :
    -(17/200:ℝ) ≤ coordinatesDot u y := by
  by_cases hn : ∀ k, 0 ≤ y k
  · linarith only [nonnegative_pair hu hn]
  · push Not at hn
    obtain ⟨j,hj⟩ := hn
    by_cases h0 : j=0
    · subst j
      have hs := Finset.sum_erase_add Finset.univ (fun k => u k*y k) (Finset.mem_univ (0:Fin 6))
      change _ = coordinatesDot u y at hs
      have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase 0,u k*y k := Finset.sum_nonneg (fun k hk =>
        mul_nonneg (hu k) (by linarith only [hj,hy.1 k 0 (Finset.mem_erase.mp hk).1]))
      have hu1 : u 0 ≤ 1 := (le_abs_self _).trans (unit_coord_bound eu 0)
      have h1 := mul_le_mul_of_nonneg_left hy0 (hu 0)
      have h2 := mul_le_mul_of_nonpos_right hu1 (by norm_num : -(17/200:ℝ) ≤ 0)
      linarith only [hs,hsum,h1,h2]
    · have hs := sum_split_pair (fun k => u k*y k) h0
      change coordinatesDot u y = _ at hs
      have hsum : 0 ≤ ∑ k ∈ others j 0,u k*y k := Finset.sum_nonneg (fun k hk =>
        mul_nonneg (hu k) (by linarith only [hj,hy.1 k j (mem_others.mp hk).2]))
      have h1 := mul_le_mul_of_nonneg_left (show -y j ≤ y 0 by
        linarith only [hy.1 0 j (Ne.symm h0)]) (hu 0)
      have h2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hu0 j)) (neg_nonneg.mpr hj.le)
      nlinarith only [hs,hsum,h1,h2]

theorem tail_negative_against_nonneg {u y : Fin 6 → ℝ} {i : Fin 6} {e : ℝ}
    (he : 0 ≤ e) (hui : u i= -e) (hu : ∀ k, k≠i → e ≤ u k)
    (hy : CornerValid y) (hyn : ∀ k, 0 ≤ y k) : 0 ≤ coordinatesDot u y := by
  have hy' := hy.2 i
  rw [abs_of_nonneg (hyn i)] at hy'
  have hs := Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
  have hx := Finset.sum_erase_add Finset.univ (fun k => u k*y k) (Finset.mem_univ i)
  change _=coordinatesDot u y at hx
  have hh : (∑ k ∈ Finset.univ.erase i,e*y k) ≤ ∑ k ∈ Finset.univ.erase i,u k*y k := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (hu k (Finset.mem_erase.mp hk).1) (hyn k)
  rw [← Finset.mul_sum] at hh
  have hyh : y i ≤ ∑ k ∈ Finset.univ.erase i,y k := by linarith only [hs,hy']
  have hg := mul_le_mul_of_nonneg_left hyh he
  rw [hui,neg_mul] at hx
  linarith only [hh,hg,hx]

theorem plus_unit_moved_neg {u y : Fin 6 → ℝ} {i : Fin 6} {e : ℝ}
    (eu : energy u=1) (hui0 : i≠0) (he : 0 ≤ e) (hui : u i= -e)
    (hu : ∀ k,k≠i → e ≤ u k) (hu0 : ∀ k,|u k| ≤ u 0)
    (hy : RetainedCorner y) (hy0 : -(17/200:ℝ) ≤ y 0) :
    -(17/200:ℝ) ≤ coordinatesDot u y := by
  by_cases hY : ∀ k,0 ≤ y k
  · linarith only [tail_negative_against_nonneg he hui hu hy.1 hY]
  · push Not at hY
    obtain ⟨j,hj⟩ := hY
    by_cases hji : i=j
    · subst j
      have hn : 0 ≤ coordinatesDot u y := by
        apply Finset.sum_nonneg
        intro k _
        by_cases hk:k=i
        · subst k
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [he,hui]) hj.le
        · exact mul_nonneg (he.trans (hu k hk)) (by linarith only [hj,hy.1.1 k i hk])
      linarith only [hn]
    · let D := others i j
      have bal := retain_six_balance hy hji hj
      have hn (k : Fin 6) (hk : k ∈ D) : 0 ≤ y k := by
        linarith only [hj,hy.1.1 k j (mem_others.mp hk).1]
      have hs := sum_split_pair (fun k => u k*y k) hji
      change coordinatesDot u y = (∑ k ∈ D,u k*y k)+u i*y i+u j*y j at hs
      rw [hui,neg_mul] at hs
      have hD (k : Fin 6) (hk : k ∈ D) : e*y k ≤ u k*y k :=
        mul_le_mul_of_nonneg_right (hu k (mem_others.mp hk).2) (hn k hk)
      have hb := mul_le_mul_of_nonneg_left bal he
      change e*(2*(-y j)) ≤ e*((∑ k ∈ D,y k)-y i) at hb
      by_cases hj0 : j=0
      · subst j
        have hsum := Finset.sum_le_sum hD
        rw [← Finset.mul_sum] at hsum
        have hn0 : 0 ≤ u 0 := he.trans (hu 0 (Ne.symm hui0))
        have hu1 : u 0 ≤ 1 := (le_abs_self _).trans (unit_coord_bound eu 0)
        have h1 := mul_le_mul_of_nonneg_left hy0 hn0
        have h2 := mul_le_mul_of_nonpos_right hu1 (by norm_num : -(17/200:ℝ) ≤ 0)
        nlinarith only [hs,hb,hsum,h1,h2,mul_nonneg he (neg_nonneg.mpr hj.le)]
      · have h0D : (0:Fin 6) ∈ D := mem_others.mpr ⟨Ne.symm hj0,Ne.symm hui0⟩
        have h0y : -y j ≤ y 0 := by linarith only [hy.1.1 0 j (Ne.symm hj0)]
        have h0u : 0 ≤ u 0-e := sub_nonneg.mpr (hu 0 (Ne.symm hui0))
        have hsu := Finset.sum_erase_add D (fun k => u k*y k) h0D
        have hsy := Finset.sum_erase_add D y h0D
        have hsye := congrArg (fun z : ℝ => e*z) hsy
        have hrest : (∑ k ∈ D.erase 0,e*y k) ≤ ∑ k ∈ D.erase 0,u k*y k :=
          Finset.sum_le_sum (fun k hk => hD k (Finset.mem_erase.mp hk).2)
        rw [← Finset.mul_sum] at hrest
        have hh := mul_le_mul_of_nonneg_left h0y h0u
        have hpay := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hu0 j)) (neg_nonneg.mpr hj.le)
        nlinarith only [hs,hb,hsu,hsye,hrest,hh,hpay,mul_nonneg he (neg_nonneg.mpr hj.le)]

#print axioms unit_axis_dom_nonneg_new
#print axioms plus_unit_moved_neg
end OSP.Borsuk
