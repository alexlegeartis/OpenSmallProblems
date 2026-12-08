import FugledeMain

namespace OSP.Fuglede

theorem primePower_of_songWang (hSW : SongWangTwoPrimes) : LabaPrimePower := by
  intro p a m hp ha A B h
  let q := if p = 2 then 3 else 2
  have hq : q.Prime := by
    dsimp [q]
    split <;> decide
  have hpq : p ≠ q := by
    by_cases he : p = 2
    · simp [q,he]
    · simpa [q,he]
  have hcop : (p^a).Coprime (q^1) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  let R := ZMod (p^a)
  let S := ZMod (q^1)
  let A' : Fin m → R × S := fun i => (A i, 0)
  let B' : Fin m → Character (R × S) := fun i => charPair (B i) 1
  have h' : SpectralPair m A' B' := by
    apply spectral_of_rows m h.pos
    intro i j
    have hx (i k : Fin m) : charValue (B' k) (A' i) = charValue (B k) (A i) := by
      change charValue (B k) (A i) * (((1 : Character S) (Multiplicative.ofAdd (0 : S))) : ℂ) = _
      simp
    simpa only [rowGram,hx] using h.ortho i j
  let e := (ZMod.chineseRemainder hcop).toAddEquiv
  have ht := hSW p q a 1 m hp hq hpq ha (by decide) _ _ (transport_spectral e.symm m A' B' h')
  have hp' : Tiles (Set.range A') := by
    apply (tiles_addEquiv_iff e.symm (Set.range A')).mp
    simpa only [←Set.range_comp,Function.comp_def] using ht
  have hh := tiles_projection_of_zero_slice (Set.range A') (by
    rintro _ ⟨i,rfl⟩
    rfl) hp'
  simpa [← Set.range_comp,Function.comp_def,A'] using hh

theorem cyclic_spectral_small_prime_support_of_songWang (hSW : SongWangTwoPrimes)
    (N m : ℕ) (hN : 0 < N) (A : CyclicRows N m) (B : CyclicCols N m) (h : SpectralPair m A B)
    (hm : m.primeFactors.card ≤ 1 ∨
      (m.primeFactors.card ≤ 2 ∧ (Odd N ∨ Even m))) : Tiles (Set.range A) :=
  cyclic_spectral_small_prime_support (primePower_of_songWang hSW) hSW N m hN A B h hm

theorem cyclic_spectral_prime_power_cardinality_of_songWang (hSW : SongWangTwoPrimes)
    (N m p a : ℕ) (hN : 0 < N) (hp : p.Prime) (hm : m = p^a)
    (A : CyclicRows N m) (B : CyclicCols N m) (h : SpectralPair m A B) :
    Tiles (Set.range A) :=
  cyclic_spectral_prime_power_cardinality (primePower_of_songWang hSW) hSW N m p a hN hp hm A B h

#print axioms primePower_of_songWang
#print axioms cyclic_spectral_small_prime_support_of_songWang
#print axioms cyclic_spectral_prime_power_cardinality_of_songWang
end OSP.Fuglede

