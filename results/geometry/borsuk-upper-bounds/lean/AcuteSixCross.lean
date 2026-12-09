import AcuteSixCore
open scoped BigOperators
namespace OSP.Borsuk

theorem signed_words_agree_on_five {ι : Type*} (s : Finset ι) (hc : s.card=5)
    {f g : ι → ℝ} (hf : ∀ k ∈ s, (f k)^2=1) (hg : ∀ k ∈ s, (g k)^2=1)
    (hp : (∏ k ∈ s, f k) = ∏ k ∈ s, g k) :
    ∃ k ∈ s, f k=g k := by
  by_contra! hn
  have he : (∏ k ∈ s, f k)=(∏ k ∈ s, -g k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rcases sq_eq_one_iff.mp (hf k hk) with h|h <;>
      rcases sq_eq_one_iff.mp (hg k hk) with e|e <;>
      first | exact (hn k hk (h.trans e.symm)).elim | linarith
  have hneg : (∏ k ∈ s, -g k)=(-1:ℝ)^s.card*(∏ k ∈ s, g k) := by
    calc
      _ = ∏ k ∈ s, (-1:ℝ)*g k := Finset.prod_congr rfl (fun k _ => by ring)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]
  have hnonzero : (∏ k ∈ s, g k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi h => by have hh := hg i hi; rw [h] at hh; norm_num at hh)
  rw [hp,hneg,hc] at he
  norm_num at he
  exact hnonzero (by linarith only [he])

theorem original_transfer_tail {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {x y : ι → ℝ} {a A B c : ℝ} (ha : 0 ≤ a) (hAn : 0 ≤ A)
    (hx : ∀ i ∈ s, |x i| ≤ A) (hy : ∀ i ∈ s, a ≤ |y i|)
    (hB : 2*a+(∑ i ∈ s,(|y i|-a)) ≤ B)
    (hcase : (∑ i ∈ s, |x i|) ≤ A ∨
      (∑ i ∈ s, |x i|) - 2*c ≤ A ∧
        ∃ i ∈ s, 0 ≤ x i*y i ∧ c ≤ |x i|) :
    0 ≤ A*B+(∑ i ∈ s, x i*y i) := by
  let W := ∑ i ∈ s, |x i|
  let P := ∑ i ∈ s,(|y i|-a)
  let Z := ∑ i ∈ s, |x i| * |y i|
  have hz : Z ≤ a*W+A*P := excess_weight_bound s hx hy
  have hm := mul_le_mul_of_nonneg_left hB hAn
  rcases hcase with h | ⟨h, i, hi, hsg, hc⟩
  · have hh := mul_le_mul_of_nonneg_left h ha
    have he : -Z ≤ ∑ i ∈ s,x i*y i := by
      dsimp [Z]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← abs_mul]
      exact neg_abs_le _
    change W ≤ A at h
    change a*W ≤ a*A at hh
    change A*(2*a+P) ≤ A*B at hm
    nlinarith only [hz,hm,hh,he,mul_nonneg ha hAn]
  · have hh := mul_le_mul_of_nonneg_left h ha
    have he := adverse_tail_with_agreement s hi hsg
    have hl := calc
      a*c ≤ a* |x i| := mul_le_mul_of_nonneg_left hc ha
      _ ≤ |x i| * |y i| := by
        rw [mul_comm a]
        exact mul_le_mul_of_nonneg_left (hy i hi) (abs_nonneg _)
    change a*(W-2*c) ≤ a*A at hh
    change -Z+2* |x i| * |y i| ≤ ∑ i ∈ s,x i*y i at he
    change A*(2*a+P) ≤ A*B at hm
    nlinarith only [hz,hm,hh,he,hl,mul_nonneg ha hAn]

#print axioms signed_words_agree_on_five
#print axioms original_transfer_tail
end OSP.Borsuk
