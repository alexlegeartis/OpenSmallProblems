import MarcusTiltGram
import Mathlib.Tactic
open scoped BigOperators
open OSP.MarcusTiltGram
namespace OSP.MarcusTiltRotate
noncomputable section

def coord1 (u v a b : ℂ) : ℂ := star u*a+star v*b
def coord2 (u v a b : ℂ) : ℂ := -v*a+u*b

theorem pair_dot (u v a b c d : ℂ)
    (huv : Complex.normSq u+Complex.normSq v=1) :
    coord1 u v a b * star (coord1 u v c d) +
      coord2 u v a b * star (coord2 u v c d) = a*star c+b*star d := by
  have K : u*(starRingEnd ℂ) u+v*(starRingEnd ℂ) v=1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, huv, Complex.ofReal_one]
  unfold coord1 coord2
  simp only [star_add,star_mul,star_star,star_neg]
  calc
    _ = (u*star u+v*star v)*(a*star c+b*star d) := by ring
    _ = _ := by change (u*(starRingEnd ℂ) u+v*(starRingEnd ℂ) v)*(a*(starRingEnd ℂ) c+b*(starRingEnd ℂ) d) = _; rw [K,one_mul]; rfl

theorem pair_unit (u v a b : ℂ) (huv : Complex.normSq u+Complex.normSq v=1)
    (hab : Complex.normSq a+Complex.normSq b=1) :
    Complex.normSq (coord1 u v a b)+Complex.normSq (coord2 u v a b)=1 := by
  have K := pair_dot u v a b a b huv
  change coord1 u v a b * (starRingEnd ℂ) (coord1 u v a b) + coord2 u v a b * (starRingEnd ℂ) (coord2 u v a b) = a*(starRingEnd ℂ) a+b*(starRingEnd ℂ) b at K
  rw [Complex.mul_conj,Complex.mul_conj,Complex.mul_conj,Complex.mul_conj,
    ← Complex.ofReal_add,← Complex.ofReal_add,hab] at K
  exact Complex.ofReal_injective K

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem gram_tilt_direction (a b : α → ℂ) (u v : ℂ)
    (huv : Complex.normSq u+Complex.normSq v=1)
    (hab : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    (((Fintype.card α+1).factorial : ℕ) : ℝ) *
      Real.exp ((∑ i, Complex.normSq (coord1 u v (a i) (b i))) -
        (3/2)*(Fintype.card α:ℝ) - (Real.log 2-1/2)) ≤
      (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))).re := by
  let A (i : α) := coord1 u v (a i) (b i)
  let B (i : α) := coord2 u v (a i) (b i)
  have J := gram2_tilt_first A B (fun i => pair_unit u v (a i) (b i) huv (hab i))
  dsimp only [A,B] at J
  change _ ≤ (∑ e : Equiv.Perm α, ∏ i, (a i*star (a (e i))+
    b i*star (b (e i)))).re
  simp_rw [show ∀ z : ℂ, (starRingEnd ℂ) z = star z from fun _ => rfl,
    pair_dot _ _ _ _ _ _ huv] at J
  exact J

#print axioms gram_tilt_direction
end
end OSP.MarcusTiltRotate
