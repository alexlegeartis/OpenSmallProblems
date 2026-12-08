import FugledeBlockRigidity
import FugledeGram

namespace OSP.Fuglede
open scoped BigOperators

theorem deleteDigitGram {R I J κ S : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq S]
    (coordinate : R →+ (κ → ℤ)) (hcoord : Function.Injective coordinate)
    (p m : ℕ) (hp : 2 ≤ p) (ha : Int.gcd p ((m : ℤ) * ((p : ℤ)-2)) = 1)
    (A Ainv Aold AoldInv : I → J → R) (digit : J → Fin p) (label : I → S)
    (hrow : ∀ i j, rowGram Aold AoldInv i j = gramDelta m i j)
    (hcol : ∀ u v, colGram Aold AoldInv u v = gramDelta m u v)
    (phase phaseInv : Fin p → I → R)
    (hphase : ∀ d i, phase d i * phaseInv d i = 1)
    (hlabel : ∀ i j, label i = label j → ∀ d, phase d i = phase d j)
    (hA : ∀ i k, Aold i k = phase (digit k) i * A i k)
    (hAinv : ∀ i k, AoldInv i k = phaseInv (digit k) i * Ainv i k)
    (hoff : ∀ i j, label i ≠ label j → ∀ d d',
      fiberGram A Ainv (Finset.univ.filter (fun k => digit k = d)) i j =
      fiberGram A Ainv (Finset.univ.filter (fun k => digit k = d')) i j) :
    ∀ i j, rowGram A Ainv i j = gramDelta m i j := by
  have hp0 : 0 < p := by omega
  let Q := fun (d : Fin p) => fiberGram A Ainv (Finset.univ.filter fun k => digit k = d)
  let D := fun (d : Fin p) (i j : I) => if label i = label j then Q d i j else 0
  let B := fun (i j : I) => if label i = label j then 0 else Q ⟨0, hp0⟩ i j
  have hsplit : ∀ d i j, D d i j + B i j = Q d i j := by
    intro d i j
    by_cases he : label i = label j
    · simp [D,B,he]
    · simpa only [D,B,he,if_false,zero_add,Q] using hoff i j he ⟨0,hp0⟩ d
  have splitSum : ∀ i j, (∑ d, Q d i j) = rowGram A Ainv i j := by
    intro i j
    exact Finset.sum_fiberwise Finset.univ digit _
  have hsame : ∀ i j, label i = label j →
      rowGram A Ainv i j = rowGram Aold AoldInv i j := by
    intro i j he
    apply Finset.sum_congr rfl
    intro k _
    rw [hA,hAinv,hlabel i j he]
    symm
    calc
      _ = (phase (digit k) j * phaseInv (digit k) j) * (A i k * Ainv j k) := by ring
      _ = _ := by rw [hphase,one_mul]
  have hsum : ∀ i j, (∑ d, D d i j) = gramDelta m i j := by
    intro i j
    by_cases he : label i = label j
    · simp only [D,he,if_true]
      rw [splitSum,hsame i j he,hrow]
    · have hne : i ≠ j := fun hij => he (hij ▸ rfl)
      simp [D,he,gramDelta,hne]
  have hIdem : ∀ d i j, (∑ k, Q d i k * Q d k j) = (m : R) * Q d i j := by
    intro d i j
    apply fiberGram_sq
    intro u hu v hv
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu hv
    rw [← hcol]
    apply Finset.sum_congr rfl
    intro k _
    rw [hAinv,hA,hu,hv]
    symm
    calc
      _ = (phase d k * phaseInv d k) * (Ainv k u * A k v) := by ring
      _ = _ := by rw [hphase,one_mul]
  have hz := blockRigidity coordinate hcoord p m hp ha label D B
    (fun d i j h => if_neg h) (fun i j h => if_pos h) hsum
    (by simpa only [hsplit] using hIdem)
  intro i j
  rw [← splitSum]
  have hdq : ∀ d, D d i j = Q d i j := fun d => by simpa only [hz,add_zero] using hsplit d i j
  simpa only [hdq] using hsum i j

#print axioms deleteDigitGram
end OSP.Fuglede

