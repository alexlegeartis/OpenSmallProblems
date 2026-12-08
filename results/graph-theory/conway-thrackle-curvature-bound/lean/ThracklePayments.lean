import ThrackleAccounting

namespace OSP.Thrackle
open scoped BigOperators

variable {F : Type*} [Fintype F]

/-- Pure mass conservation for the directed transfers between all original faces. -/
theorem total_face_transfer (d : F → ℚ) (pay : F → F → ℚ) :
    (∑ f, (d f + (∑ g, pay g f) - (∑ g, pay f g) - 10)) =
      (∑ f, d f) - 10 * (Fintype.card F : ℚ) := by
  have he : (∑ f, ∑ g, pay g f) = ∑ f, ∑ g, pay f g := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [he, add_sub_cancel_right]
  simp [Finset.sum_const, mul_comm]

/-- A high-degree vertex touched by an octagon has at least a quarter of slack. -/
theorem marked_vertex_quarter (d ell : ℕ) (hd : 4 ≤ d) (h : ell+1 ≤ d) :
    1/4 ≤ (d : ℚ) - 3 - (ell : ℚ)/4 := by
  have hd' : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have h' : (ell : ℚ)+1 ≤ d := by exact_mod_cast h
  linarith

/-- At most two type-2 boundary-gap marks land at each charged vertex. -/
theorem type_two_payment {V : Type*} (E : Finset V)
    (marks sv : V → ℚ) (b : ℚ)
    (hmass : 2*b = ∑ v ∈ E, marks v)
    (htwo : ∀ v ∈ E, marks v ≤ 2)
    (hquarter : ∀ v ∈ E, 1/4 ≤ sv v) :
    (3/2)*b ≤ 6 * ∑ v ∈ E, sv v := by
  have hEach (v : V) (hv : v ∈ E) : (3/4)*marks v ≤ 6*sv v := by
    linarith [htwo v hv,hquarter v hv]
  have hsum := Finset.sum_le_sum hEach
  simp only [← Finset.mul_sum] at hsum
  linarith

/-- The positive, nonoverlapping midpoint/corner charges pay types 1 and 3. -/
theorem regular_payment (n1 n3 s R G A : ℚ)
    (hs : s = R+G+A) (hR : 0 ≤ R) (hG : n1/2 ≤ G) (hA : n3/4 ≤ A)
    (hn1 : 0 ≤ n1) :
    (3/2)*(n1+n3) ≤ 6*s := by linarith

theorem regular_slack_decomposition (r0 s0 g0 extra : ℚ) (e : ℕ)
    (h : s0 = 9/2 + (extra+2*e)/4 - (r0+g0+e)) :
    s0 = (3-r0) + ((3-e)/2 - g0) + extra/4 := by linarith

#print axioms OSP.Thrackle.total_face_transfer
#print axioms OSP.Thrackle.type_two_payment
end OSP.Thrackle
