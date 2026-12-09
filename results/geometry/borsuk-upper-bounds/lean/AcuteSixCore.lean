import BorsukStrict
open scoped BigOperators
namespace OSP.Borsuk

theorem odd_words_agree_on_five {ι : Type*} (s : Finset ι) (hc : s.card=5)
    {f g : ι → ℝ} (hf : ∀ k ∈ s, (f k)^2=1) (hg : ∀ k ∈ s, (g k)^2=1)
    (hp : (∏ k ∈ s, f k) = -1) (hq : (∏ k ∈ s, g k) = -1) :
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
  rw [hp,hneg,hc,hq] at he
  norm_num at he

theorem adverse_tail_with_agreement {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {x y : ι → ℝ} {i : ι} (hi : i ∈ s) (hmatch : 0 ≤ x i*y i) :
    -(∑ k ∈ s, |x k| * |y k|)+2*|x i| * |y i| ≤ ∑ k ∈ s, x k*y k := by
  have hA := Finset.sum_erase_add s (fun k => |x k| * |y k|) hi
  have hB := Finset.sum_erase_add s (fun k => x k*y k) hi
  have hh : (∑ k ∈ s.erase i, -(|x k| * |y k|)) ≤ ∑ k ∈ s.erase i, x k*y k := by
    apply Finset.sum_le_sum
    intro j _
    rw [← abs_mul]
    exact neg_abs_le _
  rw [Finset.sum_neg_distrib] at hh
  have hm : |x i| * |y i|=x i*y i := by rw [← abs_mul,abs_of_nonneg hmatch]
  linarith only [hA,hB,hh,hm]

theorem excess_weight_bound {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    {A a : ℝ} (hx : ∀ i ∈ s, |x i| ≤ A) (hy : ∀ i ∈ s, a ≤ |y i|) :
    (∑ i ∈ s, |x i| * |y i|) ≤ a*(∑ i ∈ s, |x i|)+A*(∑ i ∈ s, (|y i|-a)) := by
  calc
    _ = ∑ i ∈ s, (a*|x i|+|x i| *(|y i|-a)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ s, (a*|x i|+A*(|y i|-a)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hx i hi) (sub_nonneg.mpr (hy i hi)))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem product_excess {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {e f : ι → ℝ} (he : ∀ i ∈ s, 0 ≤ e i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, e i*f i ≤ (∑ i ∈ s,e i)*(∑ i ∈ s,f i) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (he i hi)

theorem paired_transfer_tail {ι : Type*} [DecidableEq ι] (s : Finset ι) (hc:s.card=5)
    {x y : ι → ℝ} {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i ∈ s, a ≤ |x i|) (hy : ∀ i ∈ s, b ≤ |y i|)
    (hA : 2*a+(∑ i ∈ s,(|x i|-a)) ≤ A)
    (hB : 2*b+(∑ i ∈ s,(|y i|-b)) ≤ B)
    {j : ι} (hj : j ∈ s) (hmatch : 0 ≤ x j*y j) :
    0 ≤ A*B+(∑ i ∈ s, x i*y i) := by
  let e (i : ι) := |x i|-a
  let f (i : ι) := |y i|-b
  let P := ∑ i ∈ s,e i
  let Q := ∑ i ∈ s,f i
  have hE (i : ι) (hi : i ∈ s) : 0 ≤ e i := sub_nonneg.mpr (hx i hi)
  have hF (i : ι) (hi : i ∈ s) : 0 ≤ f i := sub_nonneg.mpr (hy i hi)
  have hP : 0 ≤ P := Finset.sum_nonneg hE
  have hQ : 0 ≤ Q := Finset.sum_nonneg hF
  have hsum : (∑ i ∈ s, |x i| * |y i|) = 5*a*b+a*Q+b*P+∑ i ∈ s,e i*f i := by
    calc
      _ = ∑ i ∈ s, (a*b+a*f i+b*e i+e i*f i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [e,f]; ring
      _ = _ := by
        simp [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,hc,P,Q]
        ring
  have htt : (∑ i ∈ s,e i*f i) ≤ P*Q := product_excess s hE hF
  have hind := mul_le_mul (hx j hj) (hy j hj) hb (abs_nonneg _)
  have hd := adverse_tail_with_agreement s hj hmatch
  have hAB := mul_le_mul (show 2*a+P ≤ A from hA) (show 2*b+Q ≤ B from hB)
     (by positivity : 0 ≤ 2*b+Q) (by linarith only [hA,ha,hP] : 0 ≤ A)
  nlinarith only [hsum,htt,hind,hd,hAB,mul_nonneg ha hb,mul_nonneg ha hQ,mul_nonneg hb hP]

#print axioms odd_words_agree_on_five
#print axioms paired_transfer_tail
end OSP.Borsuk
