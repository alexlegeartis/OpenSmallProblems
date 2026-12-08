import FugledeCharacter
import FugledeRemove

namespace OSP.Fuglede
open scoped BigOperators

theorem odd_prime_power_elimination
    {H : Type*} [AddCommGroup H] (p a e m : ℕ) (hp : p.Prime) (ho : 2 < p)
    (he : 0 < e) (hH : ∀ x : H, e • x = 0) (hcop : e.Coprime p) (hm : ¬p ∣ m)
    (A : Fin m → H × ZMod (p^a)) (B : Fin m → Character (H × ZMod (p^a)))
    (h : SpectralPair m A B) :
    SpectralPair m (fun i => (A i).1) (fun j => charLeft (B j)) := by
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (p^a : ℕ))
  have hprim : IsPrimitiveRoot ζ (p^a) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  have hzero : ∀ x : ZMod (p^a), p^a • x = 0 := by
    intro x
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hr0 (k : Fin m) : charValue (charRight (B k)) 1 ^ (p^a) = 1 :=
    charValue_order _ _ hzero _
  choose f hf heq using fun k => hprim.eq_pow_of_pow_eq_one (hr0 k)
  let C := fun (i k : Fin m) => charValue (charLeft (B k)) (A i).1
  let r := fun (i : Fin m) => ζ^((A i).2.val)
  have hex (i k : Fin m) : charValue (B k) (A i) = C i k * (r i)^(f k) := by
    rw [charValue_prod,charValue_of_zmod,← heq k]
    change C i k * (ζ^(f k))^((A i).2.val) = C i k * (ζ^((A i).2.val))^(f k)
    rw [← pow_mul,← pow_mul,mul_comm (f k)]
  have hc : ∀ i k, (C i k)^e = 1 := fun i k => charValue_order _ _ hH _
  have hr : ∀ i, (r i)^(p^a) = 1 := by
    intro i
    change (ζ^((A i).2.val))^(p^a) = 1
    rw [← pow_mul,mul_comm, pow_mul,hprim.pow_eq_one,one_pow]
  have hold : ∀ i j, rowGram (fun i k => C i k * (r i)^(f k))
       (fun i k => (C i k)⁻¹ * (r i)⁻¹ ^ (f k)) i j = gramDelta m i j := by
    intro i j
    simpa only [rowGram,hex,mul_inv_rev,inv_pow,mul_comm ((C j _)⁻¹)] using h.ortho i j
  apply spectral_of_rows m h.pos
  exact remove_all_digits_in_complex e p a m he hp ho hm h.pos hcop C r f hc hr hf hold

#print axioms odd_prime_power_elimination
end OSP.Fuglede

