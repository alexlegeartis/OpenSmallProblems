import AcuteSixParity
open scoped BigOperators
namespace OSP.Borsuk

theorem shift_axis_nonneg {j : Fin 6} {A a : ℝ} {x : Fin 6 → ℝ}
    (h : SixShiftAxes j A a x) : 2*a ≤ A := by
  have hP : 0 ≤ ∑ k ∈ tails j,(|x k|-a) := Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (h.2.1 k hk))
  linarith only [hP,h.2.2]

theorem shift_axis_max {j : Fin 6} {A a : ℝ} {x : Fin 6 → ℝ}
    (h : SixShiftAxes j A a x) : ∀ i ∈ tails j, |x i| ≤ A := by
  intro i hi
  have hh := Finset.single_le_sum (f := fun k => |x k|-a)
    (fun k hk => sub_nonneg.mpr (h.2.1 k hk)) hi
  linarith only [hh,h.1,h.2.2]

theorem small_tail_pair {j : Fin 6} {x y : Fin 6 → ℝ} {A B : ℝ}
    (hB : 0 ≤ B) (hx : ∑ i ∈ tails j,|x i| ≤ A)
    (hy : ∀ i ∈ tails j, |y i| ≤ B) :
    0 ≤ A*B + ∑ i ∈ tails j,x i*y i := by
  have h : (∑ i ∈ tails j,-(|x i| *B)) ≤ ∑ i ∈ tails j,x i*y i := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ -(|x i| * |y i|) := neg_le_neg (mul_le_mul_of_nonneg_left (hy i hi) (abs_nonneg _))
      _ ≤ _ := by rw [← abs_mul]; exact neg_abs_le _
  rw [Finset.sum_neg_distrib,← Finset.sum_mul] at h
  have hh := mul_le_mul_of_nonneg_right hx hB
  linarith only [h,hh]

theorem six_dot_split {j : Fin 6} {x y : Fin 6 → ℝ} {s : ℝ} (hs : s^2=1) :
    coordinatesDot x y=(s*x j)*(s*y j) + ∑ i ∈ tails j,x i*y i := by
  have he := Finset.sum_erase_add Finset.univ (fun i => x i*y i) (Finset.mem_univ j)
  change (∑ i ∈ tails j,x i*y i)+x j*y j=coordinatesDot x y at he
  have h : (s*x j)*(s*y j)=x j*y j := by calc
    _ = s^2*(x j*y j) := by ring
    _ = _ := by rw [hs,one_mul]
  linarith only [he,h]

theorem six_original_shift_acute {j : Fin 6} {x y : Fin 6 → ℝ} {s b : ℝ}
    (hs : s^2=1) (hx : SixAxisOriginal j s x) (hy : SixShiftAxes j (s*y j) b y)
    (hpar : 0 < b → (∏ i,coordSign y i) = -1) :
    0 ≤ coordinatesDot x y := by
  classical
  have hsumx := Finset.sum_erase_add Finset.univ (fun i => |x i|) (Finset.mem_univ j)
  change (∑ i ∈ tails j,|x i|)+|x j|=∑ i,|x i| at hsumx
  have hax : |x j|=s*x j := by
    have hn := hx.1
    rcases sq_eq_one_iff.mp hs with hs|hs
    · rw [hs,one_mul] at hn ⊢
      exact abs_of_nonneg hn
    · rw [hs,neg_one_mul] at hn ⊢
      exact abs_of_nonpos (by linarith)
  rw [six_dot_split (j:=j) hs]
  by_cases hz : s*x j=0
  · have hx0 (i : Fin 6) : x i=0 := by
      have hi := hx.2.1 i
      rw [hz,abs_nonpos_iff] at hi
      exact hi
    simp [hx0]
  by_cases hb : b=0
  · rw [mul_comm (s*x j) (s*y j)]
    simpa only [mul_comm (y _) (x _)] using small_tail_pair (j:=j) (x:=y) (y:=x)
      hx.1 (by simpa [hb] using hy.2.2) (fun i _ => hx.2.1 i)
  have hAn : 0 < s*x j := lt_of_le_of_ne hx.1 (Ne.symm hz)
  have hbn : 0 < b := lt_of_le_of_ne hy.1 (Ne.symm hb)
  have hBn : 0 < s*y j := lt_of_lt_of_le (by linarith only [hbn]) (shift_axis_nonneg hy)
  have hn : (tails j).Nonempty := Finset.card_pos.mp (by rw [tails_card]; decide)
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image (tails j) (fun i => |x i|) hn
  refine original_transfer_tail (tails j) (c:=|x t|) hy.1 hx.1 (fun i _ => hx.2.1 i) hy.2.1 hy.2.2 ?_
  rcases original_witness hx (t:=t) with h|⟨hp,h⟩
  · left
    linarith only [hsumx,hax,h]
  · right
    refine ⟨by linarith only [hsumx,hax,h],?_⟩
    obtain ⟨i,hi,hn⟩ := same_axis_positive_parity_agrees hs hAn hBn (hp.trans (hpar hbn).symm)
    exact ⟨i,hi,hn,ht i hi⟩

theorem six_shift_shift_acute {j : Fin 6} {x y : Fin 6 → ℝ} {s a b : ℝ}
    (hs : s^2=1) (hx : SixShiftAxes j (s*x j) a x) (hy : SixShiftAxes j (s*y j) b y)
    (hpx : 0 < a → (∏ i,coordSign x i) = -1)
    (hpy : 0 < b → (∏ i,coordSign y i) = -1) :
    0 ≤ coordinatesDot x y := by
  rw [six_dot_split (j:=j) hs]
  by_cases ha : a=0
  · exact small_tail_pair (by linarith [hy.1,shift_axis_nonneg hy])
      (by simpa [ha] using hx.2.2) (shift_axis_max hy)
  by_cases hb : b=0
  · rw [mul_comm (s*x j) (s*y j)]
    simpa only [mul_comm (y _) (x _)] using small_tail_pair (j:=j) (x:=y) (y:=x)
      (by linarith [hx.1,shift_axis_nonneg hx]) (by simpa [hb] using hy.2.2) (shift_axis_max hx)
  have ha' : 0 < a := lt_of_le_of_ne hx.1 (Ne.symm ha)
  have hb' : 0 < b := lt_of_le_of_ne hy.1 (Ne.symm hb)
  have hx' : 0 < s*x j := lt_of_lt_of_le (by linarith only [ha']) (shift_axis_nonneg hx)
  have hy' : 0 < s*y j := lt_of_lt_of_le (by linarith only [hb']) (shift_axis_nonneg hy)
  obtain ⟨i,hi,hsign⟩ := same_axis_positive_parity_agrees hs hx' hy' ((hpx ha').trans (hpy hb').symm)
  exact paired_transfer_tail (tails j) (tails_card j) hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2 hi hsign

#print axioms six_original_shift_acute
#print axioms six_shift_shift_acute
end OSP.Borsuk
