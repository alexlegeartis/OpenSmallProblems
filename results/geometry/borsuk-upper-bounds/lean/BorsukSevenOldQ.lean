import BorsukSevenMovedProfiles
open scoped BigOperators
namespace OSP.Borsuk

theorem abs_of_signed_nonneg {s x : ℝ} (hs : s^2=1) (hx : 0 ≤ s*x) : |x|=s*x := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · rw [one_mul] at hx ⊢
    exact abs_of_nonneg hx
  · rw [neg_one_mul] at hx ⊢
    exact abs_of_nonpos (by linarith only [hx])

theorem seven_abs_budget {ι : Type*} (D : Finset ι) {x y : ι → ℝ} {B c M : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hx : ∀ i ∈ D, c ≤ |x i|) (hy : ∀ i ∈ D, |y i| ≤ M)
    (hB : (∑ i ∈ D,|x i|) ≤ B+2*c)
    (hY : (∑ i ∈ D,|y i|) ≤ ((D.card:ℝ)-2)*M) :
    -(B*M) ≤ ∑ i ∈ D,x i*y i := by
  have h1 : (∑ i ∈ D,|x i| * |y i|) ≤ ∑ i ∈ D,(c*|y i|+(|x i|-c)*M) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hy i hi) (sub_nonneg.mpr (hx i hi))
    linarith only [h]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hY hc
  have h3 := mul_le_mul_of_nonneg_right hB hM
  have h4 : -(∑ i ∈ D,|x i| * |y i|) ≤ ∑ i ∈ D,x i*y i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact neg_abs_le _
  nlinarith only [h1,h2,h3,h4]

theorem seven_original_Q_tail_budget {x : Fin 6 → ℝ} {j : Fin 6} {s : ℝ}
    (hs : s^2=1) (hx : SixAxisOriginal j s x) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ i ∈ tails j,c ≤ |x i|) ∧
      (∑ i ∈ tails j,|x i|) ≤ s*x j+2*c := by
  have hn : (tails j).Nonempty := Finset.card_pos.mp (by rw [tails_card]; decide)
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image (tails j) (fun i => |x i|) hn
  have ha := abs_of_signed_nonneg hs hx.1
  have hsum := Finset.sum_erase_add Finset.univ (fun i => |x i|) (Finset.mem_univ j)
  change (∑ i ∈ tails j,|x i|)+|x j|=∑ i,|x i| at hsum
  rcases original_witness hx (t:=t) with h|⟨_,h⟩
  · exact ⟨0,le_rfl,fun i _ => abs_nonneg _,by linarith only [h,ha,hsum]⟩
  · exact ⟨|x t|,abs_nonneg _,ht,by linarith only [h,ha,hsum]⟩

theorem seven_original_Q_axis_pair {x y : Fin 6 → ℝ} {j : Fin 6} {s M : ℝ}
    (hs : s^2=1) (hx : SixAxisOriginal j s x) (hM : 0 ≤ M) (hay : M ≤ s*y j)
    (hymax : ∀ i ∈ tails j, |y i| ≤ M)
    (hysum : (∑ i ∈ tails j,|y i|) ≤ 3*M) :
    0 ≤ coordinatesDot x y := by
  obtain ⟨c,hc,hxc,hxb⟩ := seven_original_Q_tail_budget hs hx
  have hY : (∑ i ∈ tails j,|y i|) ≤ (((tails j).card:ℝ)-2)*M := by
    norm_num [tails_card]; exact hysum
  have hh := seven_abs_budget _ hM hc hxc hymax hxb hY
  have ha := mul_le_mul_of_nonneg_left hay hx.1
  rw [six_dot_split hs]
  linarith only [hh,ha]

theorem seven_original_Q_moved_tail_pair {x y : Fin 6 → ℝ} {j : Fin 6} {s A T g : ℝ}
    (hj : j≠0) (hs : s^2=1) (hx : SixAxisOriginal j s x)
    (h0 : y 0= -A) (hj' : s*y j=1)
    (hA : A ≤ 117/100) (hy : SevenYData A T g (Real.sqrt (energy y)))
    (hymax : ∀ i ∈ others 0 j, |y i| ≤ 1)
    (hyabs : (∑ i ∈ others 0 j, |y i|)=T+3*g) :
    -(17/200)*Real.sqrt (energy x)*Real.sqrt (energy y) ≤ coordinatesDot x y := by
  let D := others (0:Fin 6) j
  let B := s*x j
  let u := |x 0|
  let nx := Real.sqrt (energy x)
  let ny := Real.sqrt (energy y)
  obtain ⟨c,hc,hxc,hxb⟩ := seven_original_Q_tail_budget hs hx
  have hD' : (tails j).erase 0 = D := by
    change others j 0 = others 0 j
    exact others_symm j 0
  have hb0 : 0 ≤ B := hx.1
  have hu0 : 0 ≤ u := abs_nonneg _
  have huB : u ≤ B := hx.2.1 0
  have hT0 : (0:Fin 6) ∈ tails j := by simp [tails,Ne.symm hj]
  have hSum := Finset.sum_erase_add (tails j) (fun i => |x i|) hT0
  rw [hD'] at hSum
  have hDx : (∑ i ∈ D,|x i|) ≤ (B-u)+2*c := by linarith only [hxb,hSum]
  have hDc : ∀ i ∈ D, c ≤ |x i| := fun i hi => hxc i (by simp [tails,(mem_others.mp hi).1])
  have hDcard : D.card=4 := others_card (Ne.symm hj)
  have hyquad := (seven_moved_tail_quadratic hy).2
  have hDy : (∑ i ∈ D,|y i|) ≤ ((D.card:ℝ)-2)*1 := by
    rw [hyabs,hDcard]; norm_num; exact hyquad.le
  have hTail := seven_abs_budget D zero_le_one hc hDc hymax hDx hDy
  rw [mul_one] at hTail
  have hdot := six_dot_split (j:=j) (x:=x) (y:=y) hs
  rw [hj',mul_one] at hdot
  have hxy := Finset.sum_erase_add (tails j) (fun i => x i*y i) hT0
  rw [hD',h0] at hxy
  have hA0 := hy.g0.trans hy.gA
  have hX0 := le_abs_self (x 0)
  have hAd := mul_le_mul_of_nonneg_right hX0 hA0
  have hBase : -(A-1)*u ≤ coordinatesDot x y := by dsimp [B,u] at *; nlinarith only [hTail,hdot,hxy,hAd]
  have hnx0 : 0 ≤ nx := Real.sqrt_nonneg _
  have hny0 : 0 ≤ ny := Real.sqrt_nonneg _
  have hprod : 0 ≤ nx*ny := mul_nonneg hnx0 hny0
  by_cases hA1 : A ≤ 1
  · have haux := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA1) hu0
    change -(17/200)*nx*ny ≤ _
    nlinarith only [hBase,haux,hprod]
  · have hQ := sum_split_pair (fun k => (x k)^2) (Ne.symm hj)
    change energy x=(∑ i ∈ D,(x i)^2)+(x 0)^2+(x j)^2 at hQ
    have hxpow : (x j)^2=B^2 := by dsimp [B]; rw [mul_pow,hs,one_mul]
    have hupow : (x 0)^2=u^2 := (sq_abs (x 0)).symm
    rw [hxpow,hupow] at hQ
    have hz : 0 ≤ (∑ i ∈ D,(x i)^2) := by positivity
    have hex : 0 ≤ energy x := by nlinarith only [hQ,hz,sq_nonneg B,sq_nonneg u]
    have hnx := Real.sq_sqrt hex
    change nx^2=energy x at hnx
    have hx2 := pow_le_pow_left₀ hu0 huB 2
    have hhx : 2*u^2 ≤ nx^2 := by linarith only [hnx,hQ,hz,hx2]
    have hy2 := pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) (le_of_not_ge hA1) 2
    have hhy : 2 ≤ ny^2 := by
      change 2 ≤ (Real.sqrt (energy y))^2
      nlinarith only [hy.normA,hy2,sq_nonneg g]
    have hX : Real.sqrt 2*u ≤ nx := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hu0) hnx0).mp
      simpa only [mul_pow,Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)] using hhx
    have hY : Real.sqrt 2 ≤ ny :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) hny0).mp (by simpa only [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)] using hhy)
    have hp := mul_le_mul hX hY (Real.sqrt_nonneg _) hnx0
    have hS : (Real.sqrt 2*u)*Real.sqrt 2 = 2*u := by
      calc
        _ = (Real.sqrt 2)^2*u := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num)]
    rw [hS] at hp
    have hhh := mul_le_mul_of_nonneg_right hA hu0
    change -(17/200)*nx*ny ≤ _
    nlinarith only [hBase,hp,hhh]

#print axioms seven_original_Q_axis_pair
#print axioms seven_original_Q_moved_tail_pair
end OSP.Borsuk
