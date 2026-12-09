import BorsukSevenContactBand
open scoped BigOperators

namespace OSP.Borsuk

/-- Weighted row control of a symmetric nonnegative matrix, without eigenvalues. -/
theorem weighted_gram_abs {n : ℕ} {D : Fin n → Fin n → ℝ} {w x : Fin n → ℝ} {U : ℝ}
    (hw : ∀ i, 0<w i) (hD : ∀ i j,0≤D i j) (hsym : ∀ i j,D i j=D j i)
    (hrow : ∀ i, ∑ j,D i j*w j≤U*w i) :
    |∑ i,∑ j,D i j*(x i*x j)| ≤ U*(∑ i,(x i)^2) := by
  classical
  let f (i j : Fin n) := D i j*((x i)^2*w j/w i)
  have hs (i j : Fin n) : 2*|(x i*x j)| ≤ (x i)^2*w j/w i + (x j)^2*w i/w j := by
    rw [abs_mul]
    apply le_of_mul_le_mul_right _ (mul_pos (hw i) (hw j))
    have hh :
        ((x i)^2*w j/w i+(x j)^2*w i/w j)*(w i*w j) =
          (|x i| *w j)^2+(|x j| *w i)^2 := by
      field_simp [ne_of_gt (hw i),ne_of_gt (hw j)]
      simp only [mul_pow,sq_abs]
      <;> ring
    rw [hh]
    nlinarith only [sq_nonneg (|x i| *w j-|x j| *w i)]
  have hstep (i j : Fin n) : 2*|D i j*(x i*x j)| ≤ f i j+f j i := by
    rw [abs_mul,abs_of_nonneg (hD i j)]
    have h := mul_le_mul_of_nonneg_left (hs i j) (hD i j)
    dsimp [f]
    rw [←hsym i j]
    linarith only [h]
  have hsum : 2*(∑ i,∑ j,|D i j*(x i*x j)|) ≤ 2*(∑ i,∑ j,f i j) := by
    simp only [Finset.mul_sum]
    calc
      (∑ i,∑ j,2*|D i j*(x i*x j)|) ≤ ∑ i,∑ j,(f i j+f j i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
      _ = ∑ i,∑ j,2*f i j := by
        simp only [Finset.sum_add_distrib,←two_mul,←Finset.mul_sum]
        rw [show (∑ i,∑ j,f j i)=∑ i,∑ j,f i j from Finset.sum_comm]
        ring
  have hupper (i : Fin n) : (∑ j,f i j) ≤ U*(x i)^2 := by
    have hh : (∑ j,f i j) = ((x i)^2/w i)*(∑ j,D i j*w j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
    rw [hh]
    calc
      _ ≤ ((x i)^2/w i)*(U*w i) :=
        mul_le_mul_of_nonneg_left (hrow i) (div_nonneg (sq_nonneg _) (hw i).le)
      _ = _ := by field_simp [ne_of_gt (hw i)]
  have hS : (∑ i,∑ j,f i j) ≤ U*(∑ i,(x i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hupper i
  have htri : |∑ i,∑ j,D i j*(x i*x j)| ≤ ∑ i,∑ j,|D i j*(x i*x j)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  linarith only [htri,hsum,hS]

#print axioms weighted_gram_abs

/-- The weighted row bound for the square uses pairs of distinct indices. -/
theorem weighted_gram_matrix_square {n : ℕ} {D : Fin n → Fin n → ℝ} {w a : Fin n → ℝ} {U : ℝ}
    (hw : ∀ i,0<w i) (hD : ∀ i j,0≤D i j) (hdiag : ∀ i,D i i=0)
    (hUi : 0≤U) (ha : ∀ i,0≤a i) (hrow : ∀ i,∑ j,D i j*w j = a i*w i)
    (hprod : ∀ i j,i≠j → a i*a j≤U) :
    ∀ i, ∑ j,(∑ k,D i k*D k j)*w j ≤ U*w i := by
  classical
  intro i
  have H : (∑ j,(∑ k,D i k*D k j)*w j) = ∑ k,D i k*(a k*w k) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [←hrow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [H]
  by_cases hi : 0<a i
  · have hm (k : Fin n) : D i k*(a k*w k) ≤ (U/a i)*(D i k*w k) := by
      by_cases hk : i=k
      · subst k; simp [hdiag]
      have hka : a k≤U/a i := (le_div_iff₀ hi).2 (by rw [mul_comm];exact hprod i k hk)
      calc
        _ = a k*(D i k*w k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hka (mul_nonneg (hD i k) (hw k).le)
    calc
      _ ≤ ∑ k,(U/a i)*(D i k*w k) := Finset.sum_le_sum fun k _ => hm k
      _ = _ := by rw [←Finset.mul_sum,hrow]; field_simp [hi.ne']
  · have hi0 : a i=0 := le_antisymm (le_of_not_gt hi) (ha i)
    have hDz (j : Fin n) : D i j=0 := by
      have hb := Finset.single_le_sum (f:=fun k=>D i k*w k)
        (fun k _=>mul_nonneg (hD i k) (hw k).le) (Finset.mem_univ j)
      rw [hrow,hi0,zero_mul] at hb
      exact le_antisymm (nonpos_of_mul_nonpos_left hb (hw j)) (hD i j)
    simp [hDz,mul_nonneg hUi (hw i).le]

#print axioms weighted_gram_matrix_square
end OSP.Borsuk
