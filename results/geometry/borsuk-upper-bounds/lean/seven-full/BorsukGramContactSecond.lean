import BorsukGramContactLinearization
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

/-- Quantitative second projected Gram estimate on a centered contact span. -/
theorem projected_width_inverse_two_rows {n m : ℕ} {r U : ℝ} {D : Fin n → Fin n → ℝ}
    {p : Fin n → Fin m → ℝ} {a w ratios : Fin n → ℝ}
    (hw : ∀ i, 0<w i) (hD : ∀ i j,0≤D i j) (hsym : ∀ i j,D i j=D j i)
    (hdiag : ∀ i,D i i=0) (hU0 : 0≤U) (hU1 : U<1)
    (hrat : ∀ i,0≤ratios i) (hrow : ∀ i,∑ j,D i j*w j=ratios i*w i)
    (hprod : ∀ i j,i≠j → ratios i*ratios j≤U)
    (hg : ∀ i j,2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hz : ∑ i,a i=0) :
    let z : Fin m → ℝ := fun k => ∑ i,a i*p i k
    let b : Fin n → ℝ := fun i=>coordinatesDot z (p i)
    energy z≤2*((1+U/(1-Real.sqrt U))*energy b-∑ i,∑ j,D i j*(b i*b j)) := by
  classical
  intro z b
  let ah : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => a i/2)
  let bh : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  have hB : bh=ah+contactLinear D ah := by
    ext i
    change b i=a i/2+∑ j,D i j*(a j/2)
    have he : 2*b i=∑ j,a j*(2*coordinatesDot (p i) (p j)) := by
      unfold b
      rw [show coordinatesDot z (p i)=coordinatesDot (p i) z by simp only [coordinatesDot,mul_comm]]
      rw [general_gram_dot_combination (z:=p i) (p:=p) (a:=a),Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    have hzero : (∑ j,a j*(2*r^2-1))=0 := by rw [← Finset.sum_mul,hz,zero_mul]
    have hdiagA : (∑ j,a j*(if i=j then (1:ℝ) else 0))=a i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    simp_rw [hg,mul_add,Finset.sum_add_distrib] at he
    rw [hzero,hdiagA,zero_add] at he
    have hh : (∑ j,a j*D i j)=2*(∑ j,D i j*(a j/2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [hh] at he
    linarith only [he]
  have hτ : Real.sqrt U < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hU1)
  have hL := gram_inverse_second_bound (contactLinear D) (Real.sqrt_nonneg _) hτ
    (contactLinear_symmetric hsym) (contactLinear_norm_bound hw hD hsym hdiag hU0 hrat hrow hprod)
    ah bh hB
  have hE : energy z = ∑ i,a i*b i := by
    rw [show energy z=coordinatesDot z z by simp only [energy,coordinatesDot,pow_two]]
    exact general_gram_dot_combination
  have hin : ⟪ah,bh⟫=energy z/2 := by
    rw [hE]
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,ah,bh,WithLp.ofLp_toLp]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _=>by ring
  have hin2 : ⟪bh,contactLinear D bh⟫=∑ i,∑ j,D i j*(b i*b j) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,contactLinear_apply,bh,
      WithLp.ofLp_toLp,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  have hn : ‖bh‖^2=energy b := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hin,hin2,hn,Real.sq_sqrt hU0] at hL
  linarith only [hL]

#print axioms projected_width_inverse_two_rows
end OSP.Borsuk
