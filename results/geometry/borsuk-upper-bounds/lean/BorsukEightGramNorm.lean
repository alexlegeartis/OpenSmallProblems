import BorsukEightWeightedGram
open scoped BigOperators
namespace OSP.Borsuk

theorem gram_apply_energy {n : ℕ} (D : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hsym : ∀ i j,D i j=D j i) :
    (∑ k,(∑ i,D k i*x i)^2) = ∑ i,∑ j,(∑ k,D i k*D k j)*(x i*x j) := by
  calc
    (∑ k,(∑ i,D k i*x i)^2) = ∑ k,∑ i,∑ j,(D k i*x i)*(D k j*x j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ i,∑ k,∑ j,(D k i*x i)*(D k j*x j) := Finset.sum_comm
    _ = ∑ i,∑ j,∑ k,(D k i*x i)*(D k j*x j) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i,∑ j,(∑ k,D i k*D k j)*(x i*x j) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun k _ => by rw [hsym k i]; ring

theorem squared_weighted_gram_abs {n : ℕ} {D : Fin n → Fin n → ℝ} {w a x : Fin n → ℝ} {U : ℝ}
    (hw : ∀ i,0<w i) (hD : ∀ i j,0≤D i j) (hsym : ∀ i j,D i j=D j i)
    (hdiag : ∀ i,D i i=0) (hU : 0≤U) (ha : ∀ i,0≤a i)
    (hrow : ∀ i,∑ j,D i j*w j=a i*w i) (hprod : ∀ i j,i≠j → a i*a j≤U) :
    |∑ i,∑ j,D i j*(x i*x j)|≤Real.sqrt U*(∑ i,(x i)^2) := by
  let E (i j : Fin n) := ∑ k,D i k*D k j
  have hE (i j : Fin n) : 0≤E i j := Finset.sum_nonneg fun k _ => mul_nonneg (hD i k) (hD k j)
  have hEs (i j : Fin n) : E i j=E j i := by
    exact Finset.sum_congr rfl fun k _ => by rw [hsym i k,hsym k j]; ring
  have hEr := weighted_gram_matrix_square hw hD hdiag hU ha hrow hprod
  have hOp : (∑ k,(∑ i,D k i*x i)^2) ≤ U*(∑ i,(x i)^2) := by
    rw [gram_apply_energy D x hsym]
    exact (le_abs_self _).trans (weighted_gram_abs (x:=x) hw hE hEs hEr)
  have hCs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i=>∑ j,D i j*x j)
  have hq : (∑ i,x i*(∑ j,D i j*x j)) = ∑ i,∑ j,D i j*(x i*x j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq] at hCs
  have hN : 0≤∑ i,(x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have HH := hCs.trans (mul_le_mul_of_nonneg_left hOp hN)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hU]
  nlinarith only [HH]

#print axioms gram_apply_energy
#print axioms squared_weighted_gram_abs
end OSP.Borsuk
