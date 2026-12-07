import Init

namespace OSP.SquareGridPell

/-- Positive Pell numerators and denominators, starting at (2,1). -/
def pell : Nat → Nat × Nat
  | 0 => (2, 1)
  | n+1 => let (p,q) := pell n; (2*p+3*q, p+2*q)

theorem pell_wedge (n : Nat) :
    0 < (pell n).2 ∧ (pell n).2 ≤ (pell n).1 ∧ (pell n).1 ≤ 2 * (pell n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨h₁,h₂,h₃⟩
    change 0 < (pell n).1 + 2*(pell n).2 ∧
      (pell n).1 + 2*(pell n).2 ≤ 2*(pell n).1+3*(pell n).2 ∧
      2*(pell n).1+3*(pell n).2 ≤ 2*((pell n).1+2*(pell n).2)
    omega

theorem pell_identity (n : Nat) : (pell n).1^2 = 3*(pell n).2^2 + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let p := (pell n).1
    let q := (pell n).2
    change p^2 = 3*q^2+1 at ih
    change (2*p+3*q)^2 = 3*(p+2*q)^2+1
    grind [Nat.pow_succ, Nat.mul_add, Nat.add_mul]

theorem pell_den_step (n : Nat) :
    (pell n).2 < (pell (n+1)).2 ∧ (pell (n+1)).2 ≤ 4*(pell n).2 := by
  have h := pell_wedge n
  change (pell n).2 < (pell n).1+2*(pell n).2 ∧
    (pell n).1+2*(pell n).2 ≤ 4*(pell n).2
  omega

/-- Crossing lemma, requiring no maximization library and no choice. -/
theorem bracket (k H : Nat) (hk : 0 < k) (hH : k ≤ H) :
    ∃ n, k*(pell n).2 ≤ H ∧ H < k*(pell (n+1)).2 := by
  have grow : ∀ n, k*(pell n).2 < k*(pell (n+1)).2 := fun n =>
    Nat.mul_lt_mul_of_pos_left (pell_den_step n).1 hk
  have advance : ∀ m n, H < k*(pell n).2 + m → k*(pell n).2 ≤ H →
      ∃ j, k*(pell j).2 ≤ H ∧ H < k*(pell (j+1)).2 := by
    intro m
    induction m with
    | zero => intro n hi hlo; omega
    | succ m ih =>
      intro n hi hlo
      by_cases hx : H < k*(pell (n+1)).2
      · exact ⟨n,hlo,hx⟩
      · exact ih (n+1) (by have := grow n; omega) (by omega)
  apply advance (H+1) 0 (by omega)
  simpa [pell] using hH

theorem bracket_factor_four (k H : Nat) (hk : 0 < k) (hH : k ≤ H) :
    ∃ n, k*(pell n).2 ≤ H ∧ H < (4*k)*(pell n).2 := by
  obtain ⟨n,hlo,hhi⟩ := bracket k H hk hH
  have hf := Nat.mul_le_mul_left k (pell_den_step n).2
  refine ⟨n,hlo, Nat.lt_of_lt_of_le hhi ?_⟩
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hf

/-- The 1/8 margin beats 5/128 drift plus 9/128 tube error. Here all
phases have common unit 1/(128*d); the coefficient d may vary per comparison. -/
theorem three_grid_phase_not_integer (d z x a b : Int) (hd : 0 < d)
    (hlo : 128*d*z+16*d ≤ x) (hhi : x ≤ 128*d*z+112*d)
    (ha : -5*d ≤ a ∧ a ≤ 5*d) (hb : -9*d ≤ b ∧ b ≤ 9*d) :
    ∀ j : Int, x+a+b ≠ 128*d*j := by
  intro j heq
  by_cases hj : z < j
  · have h := Int.mul_le_mul_of_nonneg_left (show z+1 ≤ j by omega)
        (show 0 ≤ 128*d by omega)
    rw [Int.mul_add, Int.mul_one] at h
    omega
  · have h := Int.mul_le_mul_of_nonneg_left (show j ≤ z by omega) (show 0 ≤ 128*d by omega)
    omega

/-- With reciprocal tube width H (an integer), the certificate length q²/16
strictly exceeds 2^-22 H². The square inequality is denominator-cleared. -/
theorem three_grid_exact_scale (H : Nat) (hH : 128 ≤ H) :
    ∃ n, 128*(pell n).2 ≤ H ∧ H^2 < 262144*(pell n).2^2 := by
  obtain ⟨n,hlo,hhi⟩ := bracket_factor_four 128 H (by decide) hH
  let q := (pell n).2
  change H < 512*q at hhi
  have hi : H*H < (512*q)*(512*q) := by
    exact Nat.mul_lt_mul_of_lt_of_le hhi (Nat.le_of_lt hhi) (by omega)
  refine ⟨n,hlo,?_⟩
  change H^2 < 262144*q^2
  have e : (512*q)*(512*q) = (512*512)*(q*q) := by ac_rfl
  rw [e] at hi
  simpa [Nat.pow_succ] using hi

/-- Complete transfer from a realized corridor certificate at each Pell index.
The grid interface says every point belonging to any grid has an integral dual
phase. The corridor input is pre-exclusion: it provides only a pointwise
initial phase margin and the two separate drift budgets. -/
structure CorridorAt {P : Type} (InGrid : Fin 3 → P → Prop)
    (Numerator : Fin 3 → P → Int) (Denominator : Fin 3 → P → Int)
    (H q : Nat) where
  tube : P → Prop
  -- The input must realize this tube geometrically with half-length q²/32
  -- and radius 1/H. This portable core does not provide a Euclidean model.
  budget : ∀ i p, tube p → ∃ z x a b : Int,
    let d := Denominator i p
    0 < d ∧ 128*d*z+16*d ≤ x ∧ x ≤ 128*d*z+112*d ∧
    (-5*d ≤ a ∧ a ≤ 5*d) ∧ (-9*d ≤ b ∧ b ≤ 9*d) ∧
    Numerator i p = x+a+b
  integral_on_grid : ∀ i p, InGrid i p → ∃ j, Numerator i p = 128*Denominator i p*j

theorem three_grid_corridor_transfer {P : Type} {InGrid : Fin 3 → P → Prop}
    {Numerator Denominator : Fin 3 → P → Int} (H : Nat) (hH : 128 ≤ H)
    (input : ∀ n, 128*(pell n).2 ≤ H →
      CorridorAt InGrid Numerator Denominator H (pell n).2) :
    ∃ n, ∃ C : CorridorAt InGrid Numerator Denominator H (pell n).2,
      H^2 < 262144*(pell n).2^2 ∧ ∀ i p, C.tube p → ¬ InGrid i p := by
  obtain ⟨n,hq,hlen⟩ := three_grid_exact_scale H hH
  let C := input n hq
  refine ⟨n,C,hlen,?_⟩
  intro i p ht hg
  obtain ⟨z,x,a,b,hd,hlo,hhi,ha,hb,he⟩ := C.budget i p ht
  obtain ⟨j,hj⟩ := C.integral_on_grid i p hg
  exact three_grid_phase_not_integer _ _ _ _ _ hd hlo hhi ha hb j (he.symm.trans hj)

/-- Coefficient comparison in the ring with formal radical s, s²=3.
The first pair gives -3(1+s)(p-sq). The second gives
(6+4s)(p-sq)^2; its radical coefficient uses Pell's identity. -/
theorem determinant_cancellation_coefficients (p q : Int)
    (hp : p*p=3*(q*q)+1) :
    let A := 3*q-p
    let B := 3*(p-q)
    (3*A = -3*p+9*q ∧ -B = -3*p+3*q) ∧
    (-2*A*B = 6*(p*p+3*(q*q))-24*p*q ∧
      2*(A*A)+2 = 4*(p*p+3*(q*q))-12*p*q) := by
  dsimp
  constructor
  · constructor <;> omega
  · constructor <;> grind

#print axioms OSP.SquareGridPell.determinant_cancellation_coefficients
#print axioms OSP.SquareGridPell.pell_identity
#print axioms OSP.SquareGridPell.three_grid_corridor_transfer

end OSP.SquareGridPell
