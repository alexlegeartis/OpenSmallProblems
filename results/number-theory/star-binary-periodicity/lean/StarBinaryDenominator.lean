/- Borwein–Loring, Math. Comp. 54 (1990), p. 391: periodic star-binary tails.
   OSP star-binary-periodicity: exact arithmetic after clearing denominators.
   The series evaluation and the multiplicative-order input are separate. -/
namespace OSP.StarBinary

def EuclidPrime (p : Nat) : Prop := 1 < p ∧ ∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b

private theorem cancel_power {p c q : Nat} (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (j : Nat) (h : p^j ∣ q*c) : p^j ∣ q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    have hpq : p ∣ q := by
      have hm : p ∣ p^(j+1) := ⟨p^j, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      exact (hp.2 q c (Nat.dvd_trans hm h)).resolve_right hc
    obtain ⟨v,hv⟩ := hpq
    obtain ⟨w,hw⟩ := h
    have he : p*(v*c) = p*(p^j*w) := by
      rw [hv, Nat.pow_succ] at hw
      calc
        p*(v*c) = (p*v)*c := by ac_rfl
        _ = p^j*p*w := hw
        _ = p*(p^j*w) := by ac_rfl
    have hh : v*c = p^j*w := Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) he
    obtain ⟨z,hz⟩ := ih ⟨w,hh⟩
    refine ⟨z, ?_⟩
    rw [hv,hz,Nat.pow_succ]
    ac_rfl

/-- The arithmetic cancellation step for the periodic-tail formula.

Inputs: a common denominator Q for the dyadic prefix and outer scaling (Q = 2^N
in the note); D = 2^L-1 in the application, factored here as p^(t+1+s)*d;
L*A = p^t*c with p ∤ c. The analytic input is entered as its cross-multiplied
integer identity, valid also without assuming v/q is reduced. -/
theorem denominator_power {p t s c d Q P N A B L D v q : Nat}
    (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (hD : D = p^(t+1+s)*d) (hLA : L*A = p^t*c)
    (hrep : q*(D*D*P + D*(N*A+B) + L*A) = v*(Q*D*D)) :
    p^(t+2+2*s) ∣ q := by
  let E := p^(1+s)*d
  let T := E*(D*P + (N*A+B)) + c
  have hDE : D = p^t*E := by
    unfold E
    rw [hD, show t+1+s = t+(1+s) by omega, Nat.pow_add, Nat.mul_assoc]
  have he : p ∣ E := by
    unfold E
    refine ⟨p^s*d, ?_⟩
    rw [show 1+s = s+1 by omega, Nat.pow_succ]
    ac_rfl
  have hET : p ∣ E*(D*P + (N*A+B)) := by
    obtain ⟨z,hz⟩ := he
    exact ⟨z*(D*P+(N*A+B)), by rw [hz]; ac_rfl⟩
  have hT : ¬ p ∣ T := by
    intro h
    exact hc ((Nat.dvd_add_iff_right hET).2 h)
  have hNum : D*D*P + D*(N*A+B) + L*A = p^t*T := by
    unfold T
    rw [hLA, Nat.mul_add (p^t), ← Nat.mul_assoc (p^t) E, ← hDE, Nat.mul_add D (D*P)]
    ac_rfl
  have hPow : p^t*p^(t+2+2*s) = p^(t+1+s)*p^(t+1+s) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1 <;> omega
  have hDen : v*(Q*D*D) = p^t*(p^(t+2+2*s)*(v*Q*d*d)) := by
    rw [hD, ← Nat.mul_assoc (p^t), hPow]
    ac_rfl
  have hEq : p^t*(q*T) = p^t*(p^(t+2+2*s)*(v*Q*d*d)) := by
    rw [← hDen, ← hrep, hNum]
    ac_rfl
  have hpos : 0 < p^t := Nat.pow_pos (by have := hp.1; omega)
  exact cancel_power hp hT _ ⟨_,Nat.eq_of_mul_eq_mul_left hpos hEq⟩

theorem denominator_square {p t s c d Q P N A B L D v q : Nat}
    (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (hD : D = p^(t+1+s)*d) (hLA : L*A = p^t*c)
    (hrep : q*(D*D*P + D*(N*A+B) + L*A) = v*(Q*D*D)) : p^2 ∣ q := by
  have hsmall : p^2 ∣ p^(t+2+2*s) :=
    ⟨p^(t+2*s), by rw [← Nat.pow_add]; congr 1 <;> omega⟩
  exact Nat.dvd_trans hsmall (denominator_power hp hc hD hLA hrep)

/-- Given the two typed inputs supplied by the periodic-series computation and
the largest-prime order argument, the exact integer formula cannot equal 1/3.
No appeal to uniqueness of its expansion is needed. -/
theorem not_one_third_of_period_data {p t s c d Q P N A B L D : Nat}
    (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (hD : D = p^(t+1+s)*d) (hLA : L*A = p^t*c) :
    3*(D*D*P + D*(N*A+B) + L*A) ≠ Q*D*D := by
  intro h
  have hh : 1*(Q*D*D) = Q*D*D := Nat.one_mul _
  have hsq := denominator_square hp hc hD hLA (h.trans hh.symm)
  have hle : p^2 ≤ 3 := Nat.le_of_dvd (by decide) hsq
  have hge : 2^2 ≤ p^2 := Nat.pow_le_pow_left (by have := hp.1; omega) 2
  omega

end OSP.StarBinary
#print axioms OSP.StarBinary.denominator_power
#print axioms OSP.StarBinary.denominator_square
#print axioms OSP.StarBinary.not_one_third_of_period_data

namespace OSP.StarBinary

/-- The order-theoretic input is the strict bound ell < e, where e is the
valuation of the reduced ordinary-binary denominator and ell that of the
shortest period L.  This theorem checks the ensuing valuation comparison
using exact prime-power factorizations instead of a valuation library. -/
theorem square_of_order_bound {p a e ell d a0 l0 Q P N A B L D v q : Nat}
    (hp : EuclidPrime p) (hord : ell < e)
    (ha0 : ¬ p ∣ a0) (hl0 : ¬ p ∣ l0)
    (hD : D = p^(a+e)*d) (hA : A = p^a*a0) (hL : L = p^ell*l0)
    (hrep : q*(D*D*P + D*(N*A+B) + L*A) = v*(Q*D*D)) : p^2 ∣ q := by
  have hc : ¬ p ∣ l0*a0 := fun h => (hp.2 l0 a0 h).elim hl0 ha0
  have he : a+e = (a+ell)+1+(e-ell-1) := by omega
  have hD' : D = p^((a+ell)+1+(e-ell-1))*d := by rw [← he]; exact hD
  have hLA : L*A = p^(a+ell)*(l0*a0) := by rw [hL,hA,Nat.pow_add]; ac_rfl
  exact denominator_square hp hc hD' hLA hrep

end OSP.StarBinary
#print axioms OSP.StarBinary.square_of_order_bound
