import FugledeProjection
import FugledeDual

namespace OSP.Fuglede

def transportCharacter {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (χ : Character G) : Character H :=
  χ.comp e.symm.toAddMonoidHom.toMultiplicative

def transportDual {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : Additive (Character G) ≃+ Additive (Character H) where
  toFun χ := Additive.ofMul (transportCharacter e χ.toMul)
  invFun χ := Additive.ofMul (transportCharacter e.symm χ.toMul)
  left_inv χ := by
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro x
    change χ.toMul (Multiplicative.ofAdd (e.symm (e x.toAdd))) = χ.toMul x
    simp
  right_inv χ := by
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro x
    change χ.toMul (Multiplicative.ofAdd (e (e.symm x.toAdd))) = χ.toMul x
    simp
  map_add' _ _ := rfl

theorem transport_spectral {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (m : ℕ) (A : Fin m → G) (B : Fin m → Character G)
    (h : SpectralPair m A B) :
    SpectralPair m (fun i => e (A i)) (fun k => transportCharacter e (B k)) := by
  apply spectral_of_rows m h.pos
  intro i j
  have hv (i k : Fin m) : charValue (transportCharacter e (B k)) (e (A i)) =
      charValue (B k) (A i) := by
    change charValue (B k) (e.symm (e (A i))) = _
    rw [e.symm_apply_apply]
  simpa only [rowGram,hv] using h.ortho i j

theorem set_injOn_range {G H K : Type*} {A : G → H} {f : H → K}
    (h : Function.Injective (f ∘ A)) : Set.InjOn f (Set.range A) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hh
  exact congrArg A (h hh)

def crtProject (M p a : ℕ) (hc : M.Coprime p) :
    ZMod (M * p^a) ≃+ ZMod M × ZMod (p^a) :=
  (ZMod.chineseRemainder (hc.pow_right a)).toAddEquiv

def projectRows (M p a m : ℕ) (hc : M.Coprime p) (A : Fin m → ZMod (M*p^a)) :
    Fin m → ZMod M := fun i => (crtProject M p a hc (A i)).1

def projectColumns (M p a m : ℕ) (hc : M.Coprime p)
    (B : Fin m → Character (ZMod (M*p^a))) : Fin m → Character (ZMod M) :=
  fun i => charLeft (transportCharacter (crtProject M p a hc) (B i))

theorem cyclic_single_elimination (M p a m : ℕ) (hM : 0 < M)
    (hp : p.Prime) (ho : 2 < p) (hc : M.Coprime p) (hm : ¬p ∣ m)
    (A : Fin m → ZMod (M*p^a)) (B : Fin m → Character (ZMod (M*p^a)))
    (h : SpectralPair m A B) :
    SpectralPair m (projectRows M p a m hc A) (projectColumns M p a m hc B) ∧
    (Tiles (Set.range A) ↔ Tiles (Set.range (projectRows M p a m hc A))) ∧
    (Tiles (Set.range (fun i => Additive.ofMul (B i))) ↔
      Tiles (Set.range (fun i => Additive.ofMul (projectColumns M p a m hc B i)))) := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let e := crtProject M p a hc
  let A' := fun i => e (A i)
  let B' := fun i => transportCharacter e (B i)
  have hAB := transport_spectral e m A B h
  have hnew := odd_prime_power_elimination p a M m hp ho hM (zmod_nsmul_zero M) hc hm A' B' hAB
  refine ⟨hnew,?_,?_⟩
  · have hAcard : Nat.card ↑(Set.range A') = m := by
      rw [Nat.card_range_of_injective hAB.injA]
      simp
    have hpc : (Nat.card (ZMod M)).Coprime (p^a) := by
      simpa using hc.pow_right a
    have hproj := tiles_prod_iff_tiles_projection (Set.range A')
      (set_injOn_range hnew.injA) hp a (by rwa [hAcard])
      hpc (zmod_nsmul_zero (p^a)) (tijdemanDilation_proved _)
    have hleft : Tiles (Set.range A') ↔ Tiles (Set.range A) := by
      simpa only [← Set.range_comp,Function.comp_def] using tiles_addEquiv_iff e (Set.range A)
    change Tiles (Set.range A) ↔ Tiles (Set.range (fun i => (A' i).1))
    simpa only [← Set.range_comp,Function.comp_def] using hleft.symm.trans hproj
  · let U := Additive (Character (ZMod M))
    let V := Additive (Character (ZMod (p^a)))
    let d := (transportDual e).trans (dualProduct (ZMod M) (ZMod (p^a)))
    let D := fun i : Fin m => d (Additive.ofMul (B i))
    have hU : Nat.card U = M := zmod_character_card M
    have hV : Nat.card V = p^a := zmod_character_card (p^a)
    letI : Finite U := Nat.finite_of_card_ne_zero (hU ▸ hM.ne')
    letI : Finite V := Nat.finite_of_card_ne_zero (hV ▸ pow_ne_zero a hp.ne_zero)
    have hinj : Function.Injective D := d.injective.comp (Additive.ofMul.injective.comp h.injB)
    have hDcard : Nat.card ↑(Set.range D) = m := by rw [Nat.card_range_of_injective hinj]; simp
    have hfirst : Function.Injective (Prod.fst ∘ D) :=
      Additive.ofMul.injective.comp hnew.injB
    have hpc : (Nat.card U).Coprime (p^a) := by rw [hU]; exact hc.pow_right a
    have hproj := tiles_prod_iff_tiles_projection (Set.range D)
      (set_injOn_range hfirst) hp a (by rwa [hDcard])
      hpc (dual_zmod_nsmul_zero (p^a)) (tijdemanDilation_proved _)
    have hleft : Tiles (Set.range D) ↔ Tiles (Set.range (fun i => Additive.ofMul (B i))) := by
      simpa only [← Set.range_comp,Function.comp_def] using tiles_addEquiv_iff d (Set.range (fun i => Additive.ofMul (B i)))
    change Tiles (Set.range (fun i => Additive.ofMul (B i))) ↔ Tiles (Set.range (Prod.fst ∘ D))
    simpa only [← Set.range_comp] using hleft.symm.trans hproj

#print axioms cyclic_single_elimination
end OSP.Fuglede

