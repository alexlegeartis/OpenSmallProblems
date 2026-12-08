import CSSRadius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace OSP.CSS
open scoped BigOperators Matrix

def rayReal {n : ℕ} (p : Fin (n+1)→Fin n→ℤ) (i : Fin (n+1)) : Fin n→ℝ :=
  fun j => p i j

def tailMatrix {n : ℕ} (p : Fin (n+1)→Fin n→ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j=>p j.succ i

theorem positive_integer_relation_of_det {n : ℕ} (p : Fin (n+1)→Fin n→ℤ)
    (hdet : (tailMatrix p).det≠0) (u : Fin (n+1)→ℝ) (hu : ∀ i,0<u i)
    (h : ∑ i,u i • rayReal p i = 0) :
    ∃ A : Fin (n+1)→ℕ, (∀ i,0<A i) ∧ ∑ i,(A i:ℝ) • rayReal p i=0 := by
  let M := tailMatrix p
  let N : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)
  let d := M.det
  let q := M.adjugate *ᵥ (p 0)
  let a : Fin (n+1)→ℤ := Fin.cons (d^2) (fun i=> -d*q i)
  let Q : Fin n→ℝ := fun i=>q i
  have hN : N.det=(d:ℝ) := by exact (Int.castRingHom ℝ |>.map_det M).symm
  have hQ : N.adjugate *ᵥ rayReal p 0=Q := by
    have H := RingHom.map_mulVec (Int.castRingHom ℝ) M.adjugate (p 0)
    funext j
    have hj := H j
    change Q j = (((Int.castRingHom ℝ).mapMatrix M.adjugate) *ᵥ rayReal p 0) j at hj
    rw [RingHom.map_adjugate] at hj
    exact hj.symm
  have hr : N *ᵥ (fun i=>u i.succ) = (-u 0) • rayReal p 0 := by
    funext j
    have hj := congrFun h j
    rw [Fin.sum_univ_succ] at hj
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,Finset.sum_apply,smul_eq_mul] at hj
    simp only [Matrix.mulVec, dotProduct, N, Matrix.map_apply, tailMatrix, M, Pi.smul_apply, smul_eq_mul,rayReal]
    simp only [rayReal] at hj
    have S : (∑ k : Fin n, (p k.succ j:ℝ)*u k.succ) = ∑ k : Fin n, u k.succ*(p k.succ j:ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    change (∑ k : Fin n, (p k.succ j:ℝ)*u k.succ)=(-u 0)*(p 0 j:ℝ)
    rw [S,neg_mul]
    linarith
  have H := congrArg (fun z=>N.adjugate *ᵥ z) hr
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul,hQ,hN] at H
  have hp (i : Fin (n+1)) : (a i:ℝ)=((d:ℝ)^2/u 0)*u i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · change ((d^2:ℤ):ℝ)=(d:ℝ)^2/u 0*u 0
      push_cast
      field_simp [(hu 0).ne']
    · have Hj := congrFun H j
      change (d:ℝ)*u j.succ=(-u 0)*(q j:ℝ) at Hj
      change ((-d*q j:ℤ):ℝ)=(d:ℝ)^2/u 0*u j.succ
      push_cast
      field_simp [(hu 0).ne']
      linear_combination -(d:ℝ)*Hj
  have hdQ : (d:ℝ)≠0 := by exact_mod_cast hdet
  have hap (i : Fin (n+1)) : (0:ℤ)<a i := by
    have T : (0:ℝ)<(a i:ℝ) := by
      rw [hp]
      exact mul_pos (div_pos (sq_pos_of_ne_zero hdQ) (hu 0)) (hu i)
    exact_mod_cast T
  let A (i : Fin (n+1)) := (a i).toNat
  have hcast (i : Fin (n+1)) : (A i:ℝ)=a i := by exact_mod_cast (Int.toNat_of_nonneg (hap i).le)
  refine ⟨A,fun i=>by have H:=hap i; dsimp [A]; omega,?_⟩
  simp_rw [hcast,hp,←smul_smul]
  rw [←Finset.smul_sum,h,smul_zero]

#print axioms positive_integer_relation_of_det
end OSP.CSS
