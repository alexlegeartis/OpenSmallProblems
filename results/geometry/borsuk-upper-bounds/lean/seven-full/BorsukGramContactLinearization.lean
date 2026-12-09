import BorsukEightProjectedGram
import BorsukGramInverseEstimate
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

noncomputable def contactLinear {n : ℕ} (D : Fin n → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => ∑ j,D i j*x j)
  map_add' x y := by
    ext i
    simp [PiLp.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

@[simp] theorem contactLinear_apply {n : ℕ} (D : Fin n → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    contactLinear D x i = ∑ j,D i j*x j := rfl

theorem contactLinear_symmetric {n : ℕ} {D : Fin n → Fin n → ℝ}
    (hD : ∀ i j,D i j=D j i) :
    ∀ x y, ⟪contactLinear D x,y⟫=⟪x,contactLinear D y⟫ := by
  intro x y
  simp only [PiLp.inner_apply,contactLinear_apply,RCLike.inner_apply,conj_trivial,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [hD j i]; ring

theorem contactLinear_norm_bound {n : ℕ} {D : Fin n → Fin n → ℝ} {w d : Fin n → ℝ} {U : ℝ}
    (hw : ∀ i,0<w i) (hD : ∀ i j,0≤D i j) (hsym : ∀ i j,D i j=D j i)
    (hdiag : ∀ i,D i i=0) (hU : 0≤U) (hd : ∀ i,0≤d i)
    (hrow : ∀ i,∑ j,D i j*w j=d i*w i) (hprod : ∀ i j,i≠j → d i*d j≤U) :
    ∀ x, ‖contactLinear D x‖ ≤ Real.sqrt U*‖x‖ := by
  intro x
  let E (i j : Fin n) := ∑ k,D i k*D k j
  have hE (i j : Fin n) : 0≤E i j := Finset.sum_nonneg fun k _=>mul_nonneg (hD i k) (hD k j)
  have hs (i j : Fin n) : E i j=E j i :=
    Finset.sum_congr rfl fun k _=>by rw [hsym i k,hsym k j]; ring
  have hr := weighted_gram_matrix_square hw hD hdiag hU hd hrow hprod
  have hq := weighted_gram_abs (x:=x.ofLp) hw hE hs hr
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hU,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [contactLinear_apply]
  rw [gram_apply_energy D x.ofLp hsym]
  exact (le_abs_self _).trans hq

#print axioms contactLinear_norm_bound
end OSP.Borsuk
