import RelativeCyc
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OSP.Fuglede
open scoped IntermediateField

theorem inv_eq_pow_prev {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) :
    z⁻¹ = z^(n-1) := by
  have hz : z ≠ 0 := by
    intro hz
    simp [hz, show n ≠ 0 by omega] at h
  apply (mul_left_cancel₀ hz)
  rw [mul_inv_cancel₀ hz, ← pow_succ', Nat.sub_add_cancel hn, h]

theorem root_lattice (z u : ℂ) (n : ℕ) (hn : 0 < n) (hu : IsPrimitiveRoot u n)
    (hz : z^n = 1) : z ∈ Algebra.adjoin ℤ ({u} : Set ℂ) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨l, _, hl⟩ := hu.eq_pow_of_pow_eq_one hz
  rw [← hl]
  exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton u)) _

theorem root_subfield (z u : ℂ) (n : ℕ) (hn : 0 < n) (hu : IsPrimitiveRoot u n)
    (hz : z^n = 1) : z ∈ ℚ⟮u⟯ := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨l, _, hl⟩ := hu.eq_pow_of_pow_eq_one hz
  rw [← hl]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) _

noncomputable def rootCoordinate (u : ℂ) {n : ℕ} (hn : 0 < n) (hu : IsPrimitiveRoot u n) :
    let B := Algebra.adjoin.powerBasis' (hu.isIntegral hn)
    Algebra.adjoin ℤ ({u} : Set ℂ) →+ (Fin B.dim → ℤ) :=
  let B := Algebra.adjoin.powerBasis' (hu.isIntegral hn)
  B.basis.equivFun.toLinearMap.toAddMonoidHom

theorem rootCoordinate_injective (u : ℂ) {n : ℕ} (hn : 0 < n) (hu : IsPrimitiveRoot u n) :
    Function.Injective (rootCoordinate u hn hu) :=
  (Algebra.adjoin.powerBasis' (hu.isIntegral hn)).basis.equivFun.injective

theorem conj_eq_inv_root {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z^n = 1) :
    star z = z⁻¹ := by
  have hne : z ≠ 0 := by
    intro h
    simp [h,hn] at hz
  apply (mul_left_cancel₀ hne)
  rw [mul_inv_cancel₀ hne]
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hz hn]
  norm_num

#print axioms rootCoordinate_injective
#print axioms conj_eq_inv_root
end OSP.Fuglede

