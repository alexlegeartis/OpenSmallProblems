import Green25Radix

open scoped BigOperators
namespace OSP.Green25

noncomputable def digitsOf (d B x : ℕ) : Fin d → ℕ :=
  if hB : 0 < B then
    Classical.choose (encodeDigits_surj d B hB (x % B^d) (Nat.mod_lt _ (pow_pos hB d)))
  else fun _ => 0

theorem digitsOf_lt (d B x : ℕ) (hB : 0 < B) :
    ∀ i, digitsOf d B x i < B := by
  unfold digitsOf
  rw [dif_pos hB]
  exact (Classical.choose_spec (encodeDigits_surj d B hB (x % B^d)
    (Nat.mod_lt _ (pow_pos hB d)))).1

theorem encode_digitsOf (d B x : ℕ) (hB : 0 < B) :
    encodeDigits B (digitsOf d B x) = x % B^d := by
  unfold digitsOf
  rw [dif_pos hB]
  exact (Classical.choose_spec (encodeDigits_surj d B hB (x % B^d)
    (Nat.mod_lt _ (pow_pos hB d)))).2

theorem mixed_reconstruct (d B x : ℕ) (hB : 0 < B) :
    encodeDigits B (digitsOf d B x) + B^d * (x / B^d) = x := by
  rw [encode_digitsOf d B x hB]
  exact Nat.mod_add_div _ _

theorem digitsOf_encode_mixed {d : ℕ} (B z : ℕ) (hB : 0 < B) (a : Fin d → ℕ)
    (ha : ∀ i, a i < B) :
    digitsOf d B (encodeDigits B a + B^d*z) = a := by
  apply encodeDigits_inj B hB _ _ (digitsOf_lt d B _ hB) ha
  rw [encode_digitsOf d B _ hB, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (encodeDigits_lt B hB a ha)]

theorem mixed_midpoint {d : ℕ} (B x y : ℕ) (hB : 0 < B)
    (hq : x / B^d = y / B^d) (hp : ∀ i, digitsOf d B x i % 2 = digitsOf d B y i % 2) :
    2 * (encodeDigits B (fun i => (digitsOf d B x i + digitsOf d B y i)/2) +
      B^d * (x / B^d)) = x+y := by
  rw [Nat.mul_add, encodeDigits_midpoint B _ _ hp]
  have hx := mixed_reconstruct d B x hB
  have hy := mixed_reconstruct d B y hB
  rw [← hq] at hy
  rw [show 2*(B^d*(x/B^d)) = B^d*(x/B^d)+B^d*(x/B^d) by omega]
  omega

theorem mixed_difference {d : ℕ} (B x y : ℕ) (hB : 0 < B)
    (hne : x ≠ y) (hq : x / B^d = y / B^d) :
    ∃ i, digitsOf d B x i ≠ digitsOf d B y i := by
  by_contra hh
  have h : digitsOf d B x = digitsOf d B y := by
    funext i
    by_contra hno
    exact hh ⟨i,hno⟩
  have hx := mixed_reconstruct d B x hB
  rw [h,hq,mixed_reconstruct d B y hB] at hx
  exact hne hx.symm

theorem same_shift_add_mod {M x y a b z r : ℕ}
    (hx : x % M = (a+z) % M) (hy : y % M = (b+z) % M)
    (hmid : 2*r = a+b) :
    (x+y) % M = (2*r+2*z) % M := by
  rw [Nat.add_mod x y M, hx, hy, ← Nat.add_mod, hmid]
  congr 1
  omega

#print axioms digitsOf_encode_mixed
#print axioms mixed_midpoint
#print axioms mixed_difference
#print axioms same_shift_add_mod
end OSP.Green25
