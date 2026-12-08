import FugledeGram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.NormNum

namespace OSP.Fuglede
open scoped BigOperators

abbrev Character (G : Type*) [AddCommGroup G] := Multiplicative G →* ℂˣ

def charValue {G : Type*} [AddCommGroup G] (χ : Character G) (x : G) : ℂ :=
  (χ (Multiplicative.ofAdd x)).val

@[simp] theorem charValue_zero {G : Type*} [AddCommGroup G] (χ : Character G) :
    charValue χ 0 = 1 := by simp [charValue]

theorem charValue_add {G : Type*} [AddCommGroup G] (χ : Character G) (x y : G) :
    charValue χ (x+y) = charValue χ x * charValue χ y := by
  change (χ (Multiplicative.ofAdd x * Multiplicative.ofAdd y)).val = _
  simp [charValue]

theorem charValue_nsmul {G : Type*} [AddCommGroup G] (χ : Character G) (n : ℕ) (x : G) :
    charValue χ (n • x) = charValue χ x ^ n := by
  change (χ ((Multiplicative.ofAdd x)^n)).val = _
  simp [charValue]

theorem charValue_ne_zero {G : Type*} [AddCommGroup G] (χ : Character G) (x : G) :
    charValue χ x ≠ 0 := Units.ne_zero _

def charLeft {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (χ : Character (G × H)) : Character G where
  toFun x := χ (Multiplicative.ofAdd (x.toAdd, 0))
  map_one' := by change χ 1 = 1; simp
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    change (x.toAdd + y.toAdd, (0 : H)) = (x.toAdd + y.toAdd, 0+0)
    simp

def charRight {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (χ : Character (G × H)) : Character H where
  toFun x := χ (Multiplicative.ofAdd (0, x.toAdd))
  map_one' := by change χ 1 = 1; simp
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    change ((0 : G), x.toAdd + y.toAdd) = (0+0, x.toAdd + y.toAdd)
    simp

theorem charValue_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] (χ : Character (G × H))
    (x : G × H) : charValue χ x = charValue (charLeft χ) x.1 * charValue (charRight χ) x.2 := by
  have he : x = (x.1, 0) + (0,x.2) := by simp
  conv_lhs => rw [he,charValue_add]
  rfl

theorem charValue_of_zmod {n : ℕ} [NeZero n] (χ : Character (ZMod n)) (x : ZMod n) :
    charValue χ x = charValue χ 1 ^ x.val := by
  have h : x.val • (1 : ZMod n) = x := by simp [nsmul_eq_mul]
  rw [← charValue_nsmul,h]

theorem charValue_order {G : Type*} [AddCommGroup G] (χ : Character G) (e : ℕ)
    (he : ∀ x : G, e • x = 0) (x : G) : charValue χ x ^ e = 1 := by
  rw [← charValue_nsmul,he,charValue_zero]

def SpectralRows {G : Type*} [AddCommGroup G] {m : ℕ}
    (A : Fin m → G) (B : Fin m → Character G) : Prop :=
  ∀ i j, rowGram (fun i k => charValue (B k) (A i))
    (fun i k => (charValue (B k) (A i))⁻¹) i j = gramDelta m i j

structure SpectralPair {G : Type*} [AddCommGroup G] (m : ℕ)
    (A : Fin m → G) (B : Fin m → Character G) : Prop where
  pos : 0 < m
  injA : Function.Injective A
  injB : Function.Injective B
  ortho : SpectralRows A B

theorem spectral_of_rows {G : Type*} [AddCommGroup G] (m : ℕ)
    (hm : 0 < m) (A : Fin m → G) (B : Fin m → Character G)
    (h : SpectralRows A B) : SpectralPair m A B := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hin (χ : Character G) (x : G) : charValue χ x * (charValue χ x)⁻¹ = 1 :=
    mul_inv_cancel₀ (charValue_ne_zero _ _)
  refine ⟨hm,?_,?_,h⟩
  · intro i j hij
    by_contra hne
    have he := h i j
    change (∑ k : Fin m, charValue (B k) (A i) * (charValue (B k) (A j))⁻¹) = _ at he
    simp [hij,hin,gramDelta,hne] at he
    exact hm.ne' he
  · intro i j hij
    by_contra hne
    have he := col_of_rowGram (fun i k => charValue (B k) (A i))
      (fun i k => (charValue (B k) (A i))⁻¹) m hmC h i j
    simp only [colGram,hij,gramDelta,hne,if_false] at he
    simp [mul_comm,hin] at he
    exact hm.ne' he

#print axioms spectral_of_rows
end OSP.Fuglede

