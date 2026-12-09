import BorsukSixHalfScalar
open scoped BigOperators
namespace OSP.Borsuk

def LowerHalf (q : ℝ) (x : Fin 5 → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ x i+x j) ∧ ∀ i, (1+q)*|x i| ≤ ∑ j, x j

theorem lower_half_pair_scaled {q : ℝ} (hq : 1 ≤ q)
    (hl : 3/2 ≤ 2/q) (hl' : 2/q ≤ 3)
    {x y : Fin 5 → ℝ} {i j : Fin 5} (hij : i ≠ j)
    (hx : LowerHalf q x) (hy : LowerHalf q y) (hxi : x i = -1) (hyj : y j = -1) :
    -((2*(2/q)-3)/((2/q)^2+4))*(Real.sqrt (energy x)*Real.sqrt (energy y)) ≤ coordinatesDot x y := by
  let D := others i j
  let P := ∑ k ∈ D,(x k-1)
  let Q := ∑ k ∈ D,(y k-1)
  have hNc : D.card=3 := others_card hij
  have hb (k : Fin 5) (hk : k ≠ i) : 1 ≤ x k := by linarith only [hx.1 k i hk,hxi]
  have hc (k : Fin 5) (hk : k ≠ j) : 1 ≤ y k := by linarith only [hy.1 k j hk,hyj]
  have hbx := hb j (Ne.symm hij)
  have hcy := hc i hij
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (hb k (mem_others.mp hk).2))
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (hc k (mem_others.mp hk).1))
  have hP' : P=(∑ k ∈ D,x k)-3 := by simp [P,Finset.sum_sub_distrib,hNc]
  have hQ' : Q=(∑ k ∈ D,y k)-3 := by simp [Q,Finset.sum_sub_distrib,hNc]
  have hz : q*(2/q)=2 := by
    have hq0 : q≠0 := by linarith only [hq]
    field_simp
  have hPr : max 0 (x j-2/q) ≤ P := by
    apply max_le hP0
    have h := hx.2 j
    rw [abs_of_nonneg (by linarith only [hbx])] at h
    have hn := sum_split_pair x hij
    change _ = (∑ k ∈ D,x k)+x i+x j at hn
    by_cases hp : 0 ≤ x j-2/q
    · have hh := mul_le_mul_of_nonneg_right hq hp
      nlinarith only [h,hn,hxi,hP',hh,hz]
    · linarith only [hp,hP0]
  have hQr : max 0 (y i-2/q) ≤ Q := by
    apply max_le hQ0
    have h := hy.2 i
    rw [abs_of_nonneg (by linarith only [hcy])] at h
    have hn := sum_split_pair y hij
    change _ = (∑ k ∈ D,y k)+y i+y j at hn
    by_cases hp : 0 ≤ y i-2/q
    · have hh := mul_le_mul_of_nonneg_right hq hp
      nlinarith only [h,hn,hyj,hQ',hh,hz]
    · linarith only [hp,hQ0]
  have hEx : (x j)^2+4 ≤ energy x := by
    have hs := sum_split_pair (fun k => (x k)^2) hij
    change energy x=(∑ k ∈ D,(x k)^2)+(x i)^2+(x j)^2 at hs
    rw [hxi] at hs
    have ht : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,(x k)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have he := hb k (mem_others.mp hk).2
      nlinarith only [he,sq_nonneg (x k-1)]
    simp [hNc] at ht
    linarith only [ht,hs]
  have hEy : (y i)^2+4 ≤ energy y := by
    have hs := sum_split_pair (fun k => (y k)^2) hij
    change energy y=(∑ k ∈ D,(y k)^2)+(y i)^2+(y j)^2 at hs
    rw [hyj] at hs
    have ht : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,(y k)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have he := hc k (mem_others.mp hk).1
      nlinarith only [he,sq_nonneg (y k-1)]
    simp [hNc] at ht
    linarith only [ht,hs]
  have hdot : 3-x j-y i+P+Q ≤ coordinatesDot x y := by
    have hs := sum_split_pair (fun k => x k*y k) hij
    change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x i*y i+x j*y j at hs
    rw [hxi,hyj,neg_one_mul,mul_neg_one] at hs
    have ht : (∑ k ∈ D,(x k+y k-1)) ≤ ∑ k ∈ D,x k*y k := by
      apply Finset.sum_le_sum
      intro k hk
      have he := sub_nonneg.mpr (hb k (mem_others.mp hk).2)
      have hf := sub_nonneg.mpr (hc k (mem_others.mp hk).1)
      nlinarith only [mul_nonneg he hf]
    simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,hNc] at ht
    linarith only [ht,hs,hP',hQ']
  exact lower_half_scalar (by linarith only [hbx]) (by linarith only [hcy]) hl hl' hPr hQr hEx hEy hdot

#print axioms lower_half_pair_scaled
end OSP.Borsuk
