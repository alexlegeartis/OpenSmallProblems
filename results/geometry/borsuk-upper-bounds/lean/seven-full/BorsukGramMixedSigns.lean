import BorsukGramContactSecond
open scoped BigOperators
namespace OSP.Borsuk

/-- Only the mixed terms through the possibly positive coordinate can
increase the negative of the contact quadratic form. -/
theorem contact_quadratic_one_positive
    {n : ℕ} {D : Fin n → Fin n → ℝ} {z w : Fin n → ℝ} {M ell : ℝ} (k : Fin n)
    (hD : ∀ i j,0≤D i j) (hsym : ∀ i j,D i j=D j i) (hdiag : D k k=0)
    (hz : ∀ j,j≠k → z j≤0) (hM : 0≤M) (hw : ∀ j,0≤w j)
    (hzw : ∀ j,j≠k → -z j≤M*w j)
    (hrow : ∑ j,D k j*w j=ell-w k) :
    -(∑ i,∑ j,D i j*(z i*z j)) ≤ 2*max (z k) 0*(ell-w k)*M := by
  classical
  have hrow' : 0≤ell-w k := by
    rw [←hrow]
    exact Finset.sum_nonneg fun j _=>mul_nonneg (hD k j) (hw j)
  let Q (i j : Fin n) := D i j*(z i*z j)
  let C (j : Fin n) := D k j*(max (z k) 0*(M*w j))
  have hC (j : Fin n) : 0≤C j :=
    mul_nonneg (hD k j) (mul_nonneg (le_max_right _ _) (mul_nonneg hM (hw j)))
  have hL (j : Fin n) : -Q k j≤C j := by
    by_cases hj : j=k
    · subst j; simp [Q,C,hdiag]
    have hz' : 0≤-z j := neg_nonneg.mpr (hz j hj)
    have hh := mul_le_mul (le_max_left (z k) 0) (hzw j hj) hz'
      (le_max_right (z k) 0)
    have hx := mul_le_mul_of_nonneg_left hh (hD k j)
    dsimp [Q,C]
    nlinarith only [hx]
  have hsymQ (i j : Fin n) : Q i j=Q j i := by dsimp [Q]; rw [hsym i j,mul_comm (z i) (z j)]
  have hs (i j : Fin n) :
      -Q i j ≤ (if i=k then C j else 0)+(if j=k then C i else 0) := by
    by_cases hi : i=k
    · subst i
      simp only [if_pos rfl]
      exact (hL j).trans (le_add_of_nonneg_right (by split <;> simp [hC]))
    by_cases hj : j=k
    · subst j
      simpa [hi,hsymQ i k] using hL i
    have hp := mul_nonneg (hD i j) (mul_nonneg_of_nonpos_of_nonpos (hz i hi) (hz j hj))
    simpa [hi,hj,Q] using neg_nonpos.mpr hp
  have hS :
      (∑ i,∑ j,-Q i j) ≤ ∑ i,∑ j,((if i=k then C j else 0)+(if j=k then C i else 0)) :=
    Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hs i j
  have hb : (∑ i,∑ j,(if i=k then C j else 0))=∑ j,C j := by
    rw [Finset.sum_comm]
    simp
  have hb' : (∑ i,∑ j,(if j=k then C i else 0))=∑ j,C j := by simp
  have hEc : (∑ j,C j)=max (z k) 0*M*(ell-w k) := by
    rw [←hrow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by dsimp [C]; ring
  simp only [Finset.sum_add_distrib,hb,hb',hEc,Finset.sum_neg_distrib] at hS
  dsimp [Q] at hS
  nlinarith only [hS]

#print axioms contact_quadratic_one_positive
end OSP.Borsuk
