import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

namespace OSP.Fuglede
open Polynomial
open scoped BigOperators

noncomputable def frequencyPoly {K J : Type*} [Field K] [Fintype J] (c : J → K) (f : J → ℕ) : K[X] :=
  ∑ j, monomial (f j) (c j)

theorem coeff_frequencyPoly {K J : Type*} [Field K] [Fintype J] (c : J → K) (f : J → ℕ) (n : ℕ) :
    (frequencyPoly c f).coeff n = ∑ j ∈ Finset.univ.filter (fun j => f j = n), c j := by
  rw [frequencyPoly,Polynomial.finsetSum_coeff,Finset.sum_filter]
  simp [coeff_monomial,eq_comm]

theorem degree_frequencyPoly {K J : Type*} [Field K] [Fintype J] (c : J → K) (f : J → ℕ)
    (b : ℕ) (hb : 0 < b) (h : ∀ j, f j < b) : (frequencyPoly c f).natDegree < b := by
  have hj : ∀ j ∈ (Finset.univ : Finset J), (monomial (f j) (c j)).natDegree ≤ b-1 :=
    fun j _ => (natDegree_monomial_le (c j)).trans (by have := h j; omega)
  have ht := natDegree_sum_le_of_forall_le (s := (Finset.univ : Finset J)) (n := b-1)
    (fun j => monomial (f j) (c j)) hj
  exact lt_of_le_of_lt ht (by omega)

theorem eval_frequencyPoly {K J : Type*} [Field K] [Fintype J] [Algebra K ℂ]
    (c : J → K) (f : J → ℕ) (θ : ℂ) :
    aeval θ (frequencyPoly c f) = ∑ j, algebraMap K ℂ (c j) * θ^(f j) := by
  simp [frequencyPoly,aeval_monomial]

theorem fiber_frequencyPoly {K J : Type*} [Field K] [Fintype J] [Algebra K ℂ]
    (c : J → K) (f : J → ℕ) (θ : ℂ) (h d : ℕ) (hh : 0 < h) :
    (∑ j ∈ Finset.univ.filter (fun j => f j / h = d),
      algebraMap K ℂ (c j) * θ^(f j % h)) =
      ∑ s ∈ Finset.range h, algebraMap K ℂ ((frequencyPoly c f).coeff (s+d*h)) * θ^s := by
  have hm : ∀ j : J, f j % h ∈ Finset.range h := fun j =>
    Finset.mem_range.mpr (Nat.mod_lt _ hh)
  rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => hm j)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [coeff_frequencyPoly, map_sum,Finset.sum_mul]
  have hsets : (Finset.univ.filter (fun j => f j / h = d)).filter (fun j => f j % h = s)
      = Finset.univ.filter (fun j => f j = s+d*h) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h1,h2⟩
      have he := Nat.mod_add_div (f j) h
      rw [h1,h2,mul_comm h d] at he
      exact he.symm
    · intro he
      rw [he,Nat.mul_comm d h, Nat.add_mul_div_left _ _ hh, Nat.add_mul_mod_self_left]
      have hs' := Finset.mem_range.mp hs
      simp [Nat.div_eq_of_lt hs',Nat.mod_eq_of_lt hs']
  rw [← hsets]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

#print axioms fiber_frequencyPoly
end OSP.Fuglede

