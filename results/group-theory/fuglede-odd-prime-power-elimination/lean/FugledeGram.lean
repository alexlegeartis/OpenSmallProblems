import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace OSP.Fuglede
open scoped BigOperators

def rowGram {R I J : Type*} [CommRing R] [Fintype J]
    (A : I → J → R) (Ainv : I → J → R) (i j : I) : R :=
  ∑ k, A i k * Ainv j k

def colGram {R I J : Type*} [CommRing R] [Fintype I]
    (A : I → J → R) (Ainv : I → J → R) (i j : J) : R :=
  ∑ k, Ainv k i * A k j

def gramDelta {R I : Type*} [CommRing R] [DecidableEq I] (m : ℕ) (i j : I) : R :=
  if i = j then m else 0

theorem col_of_rowGram {R I : Type*} [Field R] [Fintype I] [DecidableEq I]
    (A Ainv : I → I → R) (m : ℕ) (hm : (m : R) ≠ 0)
    (hr : ∀ i j, rowGram A Ainv i j = gramDelta m i j) :
    ∀ i j, colGram A Ainv i j = gramDelta m i j := by
  let M : Matrix I I R := Matrix.of A
  let N : Matrix I I R := Matrix.of (fun i j => Ainv j i)
  have he : M * N = (m : R) • 1 := by
    ext i j
    simpa [M,N,Matrix.mul_apply,Matrix.one_apply,gramDelta,rowGram] using hr i j
  have hMN : M * ((m : R)⁻¹ • N) = 1 := by
    rw [Matrix.mul_smul,he,inv_smul_smul₀ hm]
  have hNM := mul_eq_one_comm.mp hMN
  rw [Matrix.smul_mul] at hNM
  have hs := congrArg (fun K : Matrix I I R => (m : R) • K) hNM
  rw [smul_inv_smul₀ hm] at hs
  intro i j
  have hh := congrFun (congrFun hs i) j
  simpa [M,N,Matrix.mul_apply,Matrix.one_apply,gramDelta,colGram] using hh

def fiberGram {R I J : Type*} [CommRing R] [DecidableEq J]
    (A Ainv : I → J → R) (T : Finset J) (i j : I) : R :=
  ∑ k ∈ T, A i k * Ainv j k

theorem fiberGram_sq {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq J]
    (A Ainv : I → J → R) (T : Finset J) (m : ℕ)
    (h : ∀ u ∈ T, ∀ v ∈ T, colGram A Ainv u v = gramDelta m u v)
    (i j : I) :
    (∑ k, fiberGram A Ainv T i k * fiberGram A Ainv T k j)
      = (m : R) * fiberGram A Ainv T i j := by
  simp only [fiberGram,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  have hterm : ∀ v ∈ T,
      (∑ k, (A i v * Ainv k v) * (A k u * Ainv j u))
        = (A i v * Ainv j u) * colGram A Ainv v u := by
    intro v hv
    rw [colGram,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_congr rfl (fun v hv => by rw [h v hv u hu])]
  simp [gramDelta,eq_comm,hu,mul_assoc,mul_comm]

#print axioms col_of_rowGram
#print axioms fiberGram_sq
end OSP.Fuglede

