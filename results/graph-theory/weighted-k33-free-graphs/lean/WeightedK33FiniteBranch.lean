import Init

namespace OSP.WeightedK33FiniteBranch

set_option maxRecDepth 6000
set_option maxHeartbeats 500000

def scale : Nat := 1000000
def denom : Nat := 2*scale*324

def cubeFloor (n : Nat) : Nat :=
  [0,1000000,1587401,2080083,2519842,2924017,3301927,3659305].getD n 0

theorem floor_certificate : ∀ n : Fin 8,
    cubeFloor n.val^3 ≤ n.val*n.val*scale^3 ∧
      n.val*n.val*scale^3 < (cubeFloor n.val+1)^3 := by decide

def stepLower (k : Nat) : Nat := cubeFloor k - cubeFloor (k-1) - 1

def expNumA (d j : Nat) : Nat := 109*(stepLower d+stepLower j)
def expNumB (d j : Nat) : Nat :=
  109*(cubeFloor d+cubeFloor j+(d-1)*stepLower j+(j-1)*stepLower d)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-- Scale the Taylor polynomial by b^order·order!. Increasing the order
by one multiplies all old terms by b·(order+1) and adds a^(order+1).
This division-free recurrence avoids enormous definitional Nat division. -/
def taylorScaled (a b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (b*(n+1))*taylorScaled a b n+a^(n+1)

def norm : Nat := denom^12*fact 12
def pA (d j : Nat) : Nat := taylorScaled (expNumA d j) denom 12
def pB (d j : Nat) : Nat := taylorScaled (expNumB d j) denom 12

def bound (d : Nat) : Nat :=
  match d with
  | 3 => 997 | 4 => 980 | 5 => 969 | 6 => 959 | 7 => 952 | _ => 0

def row (d j : Nat) : Prop :=
  0 < expNumA d j ∧ 0 < expNumB d j ∧
  1000*norm*(5*pB d j+2*pA d j) < bound d*5*pA d j*pB d j

theorem row3 : ∀ j : Fin 4, 0<j.val → row 3 j.val := by unfold row; decide
theorem row4 : ∀ j : Fin 5, 0<j.val → row 4 j.val := by unfold row; decide
theorem row5 : ∀ j : Fin 6, 0<j.val → row 5 j.val := by unfold row; decide
theorem row6 : ∀ j : Fin 7, 0<j.val → row 6 j.val := by unfold row; decide
theorem row7 : ∀ j : Fin 8, 0<j.val → row 7 j.val := by unfold row; decide

theorem all_25_rows (d j : Nat) (hd₁ : 3≤d) (hd₂ : d≤7) (hj₁ : 1≤j) (hj₂ : j≤d) : row d j := by
  have h : d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact row3 ⟨j,by omega⟩ hj₁
  · exact row4 ⟨j,by omega⟩ hj₁
  · exact row5 ⟨j,by omega⟩ hj₁
  · exact row6 ⟨j,by omega⟩ hj₁
  · exact row7 ⟨j,by omega⟩ hj₁

/-- Exact transfer from the two reciprocal Taylor bounds to the weighted
recurrence inequality. All inputs are arbitrary nonnegative fractions. -/
theorem branch_from_enclosures (d j uN uD vN vD : Nat)
    (hd₁ : 3≤d) (hd₂ : d≤7) (hj₁ : 1≤j) (hj₂ : j≤d)
    (huD : 0<uD) (hvD : 0<vD)
    (ha : uN*pA d j ≤ norm*uD) (hb : vN*pB d j ≤ norm*vD) :
    1000*(5*uN*vD+2*vN*uD) < bound d*5*uD*vD := by
  let a := pA d j
  let b := pB d j
  change uN*a ≤ norm*uD at ha
  change vN*b ≤ norm*vD at hb
  have h1 := Nat.mul_le_mul_left (5*b*vD) ha
  have h2 := Nat.mul_le_mul_left (2*a*uD) hb
  have hsum := Nat.mul_le_mul_left 1000 (Nat.add_le_add h1 h2)
  have hL : 1000*(5*uN*vD+2*vN*uD)*(a*b) =
      1000*((5*b*vD)*(uN*a)+(2*a*uD)*(vN*b)) := by
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl
  have hR : 1000*((5*b*vD)*(norm*uD)+(2*a*uD)*(norm*vD)) =
      (1000*norm*(5*b+2*a))*(uD*vD) := by
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl
  rw [←hL,hR] at hsum
  have c := (all_25_rows d j hd₁ hd₂ hj₁ hj₂).2.2
  change 1000*norm*(5*b+2*a) < bound d*5*a*b at c
  have hstrict := Nat.mul_lt_mul_of_pos_right c (Nat.mul_pos huD hvD)
  have he : (bound d*5*a*b)*(uD*vD)=(bound d*5*uD*vD)*(a*b) := by ac_rfl
  rw [he] at hstrict
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hsum hstrict)

/-- In particular the omit-plus-include coefficient is strictly below one. -/
theorem certified_branch_strict (d j uN uD vN vD : Nat)
    (hd₁ : 3≤d) (hd₂ : d≤7) (hj₁ : 1≤j) (hj₂ : j≤d)
    (huD : 0<uD) (hvD : 0<vD)
    (ha : uN*pA d j ≤ norm*uD) (hb : vN*pB d j ≤ norm*vD) :
    5*uN*vD+2*vN*uD < 5*uD*vD := by
  have h := branch_from_enclosures d j uN uD vN vD hd₁ hd₂ hj₁ hj₂ huD hvD ha hb
  have hd : d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  have hb' : bound d ≤ 1000 := by rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have H := Nat.mul_le_mul_right (5*uD*vD) hb'
  have H' : bound d*5*uD*vD ≤ 1000*(5*uD*vD) := by
    simpa only [Nat.mul_assoc] using H
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h H')

theorem appendix_tail_and_crossing :
    147*10^3 > 64*13^3 ∧
    2*taylorScaled 23 15 5 > 9*15^5*fact 5 ∧
    (127:Nat)^3-32*40^3=383 ∧ 73^40*5^47>7^127 := by decide

#print axioms OSP.WeightedK33FiniteBranch.all_25_rows
#print axioms OSP.WeightedK33FiniteBranch.certified_branch_strict
#print axioms OSP.WeightedK33FiniteBranch.appendix_tail_and_crossing

end OSP.WeightedK33FiniteBranch
