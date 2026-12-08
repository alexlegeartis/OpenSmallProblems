import FugledeProjection

namespace OSP.Fuglede

noncomputable def characterMatrix {G : Type*} [AddCommGroup G] {m : ℕ}
    (A : Fin m → G) (B : Fin m → Character G) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (fun i j => charValue (B j) (A i))

theorem standard_spectralPair_iff {G : Type*} [AddCommGroup G] [Finite G] (m : ℕ)
    (A : Fin m → G) (B : Fin m → Character G) :
    SpectralPair m A B ↔ 0 < m ∧
      characterMatrix A B * (characterMatrix A B).conjTranspose = (m : ℂ) • 1 ∧
      (characterMatrix A B).conjTranspose * characterMatrix A B = (m : ℂ) • 1 := by
  have hz : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hs (i k : Fin m) : star (charValue (B k) (A i)) = (charValue (B k) (A i))⁻¹ :=
    conj_eq_inv_root hz (charValue_order _ _ (fun _ => card_nsmul_eq_zero') _)
  constructor
  · intro h
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
    have hcol := col_of_rowGram _ _ m hmC h.ortho
    refine ⟨h.pos,?_,?_⟩
    · ext i j
      simpa [characterMatrix,Matrix.mul_apply,Matrix.one_apply,gramDelta,rowGram,hs]
        using h.ortho i j
    · ext i j
      simpa [characterMatrix,Matrix.mul_apply,Matrix.one_apply,gramDelta,colGram,hs]
        using hcol i j
  · rintro ⟨hm,hr,hc⟩
    apply spectral_of_rows m hm
    intro i j
    have he := congrFun (congrFun hr i) j
    simpa [characterMatrix,Matrix.mul_apply,Matrix.one_apply,gramDelta,rowGram,hs] using he

theorem odd_prime_power_elimination_exponent {H : Type*} [AddCommGroup H] [Finite H]
    (p a m : ℕ) (hp : p.Prime) (ho : Odd p) (hcop : ¬p ∣ AddMonoid.exponent H)
    (hm : ¬p ∣ m)
    (A : Fin m → H × ZMod (p^a)) (B : Fin m → Character (H × ZMod (p^a)))
    (h : SpectralPair m A B) :
    SpectralPair m (fun i => (A i).1) (fun j => charLeft (B j)) := by
  have hgt : 2 < p := by have := hp.two_le; obtain ⟨k,hk⟩ := ho; omega
  have he : 0 < AddMonoid.exponent H :=
    AddMonoid.exponent_pos_of_exists (Nat.card H) Nat.card_pos (fun _ => card_nsmul_eq_zero')
  have hz (x : H) : AddMonoid.exponent H • x = 0 :=
    congrArg Multiplicative.toAdd (Monoid.pow_exponent_eq_one (Multiplicative.ofAdd x))
  exact odd_prime_power_elimination p a _ m hp hgt he hz
    (hp.coprime_iff_not_dvd.mpr hcop).symm hm A B h

#print axioms standard_spectralPair_iff
#print axioms odd_prime_power_elimination_exponent
end OSP.Fuglede

