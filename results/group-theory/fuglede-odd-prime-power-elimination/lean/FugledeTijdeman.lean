import FugledeTiling
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace OSP.Fuglede
open scoped BigOperators
open AddMonoidAlgebra

noncomputable def tilePoly {R G I : Type*} [Semiring R] [Fintype I]
    (f : I → G) : AddMonoidAlgebra R G :=
  ∑ i, single (f i) 1

theorem tilePoly_coeff_of_bijective {R G I : Type*} [Semiring R] [Fintype I]
    {f : I → G} (hf : Function.Bijective f) (z : G) :
    (tilePoly (R := R) f).coeff z = 1 := by
  classical
  obtain ⟨i, hi⟩ := hf.2 z
  simp only [tilePoly, coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    have hn : f j ≠ z := fun h => hj (hf.1 (h.trans hi.symm))
    simp [hn]
  · simp

theorem tilePoly_mul {R G I J : Type*} [Semiring R] [AddMonoid G]
    [Fintype I] [Fintype J] (f : I → G) (g : J → G) :
    tilePoly (R := R) f * tilePoly g = tilePoly (fun x : I × J => f x.1 + g x.2) := by
  simp [tilePoly, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem tilePoly_single_mul_regular {R G : Type*} [CommSemiring R] [AddGroup G]
    [Fintype G] (g : G) :
    single g (1 : R) * tilePoly (id : G → G) = tilePoly id := by
  classical
  ext z
  simp [coeff_single_mul_apply, tilePoly_coeff_of_bijective Function.bijective_id]

theorem tilePoly_mul_regular {R G I : Type*} [CommSemiring R] [AddGroup G]
    [Fintype G] [Fintype I] (f : I → G) :
    tilePoly (R := R) f * tilePoly (id : G → G) =
      (Fintype.card I : R) • tilePoly id := by
  change (∑ i, single (f i) 1) * tilePoly id = _
  rw [Finset.sum_mul]
  simp only [tilePoly_single_mul_regular, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul R _ _).symm

theorem tilePoly_pow_mul_regular {R G I : Type*} [CommSemiring R] [AddGroup G]
    [Fintype G] [Fintype I] (f : I → G) (n : ℕ) :
    tilePoly (R := R) f ^ n * tilePoly (id : G → G) =
      ((Fintype.card I : R) ^ n) • tilePoly id := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, tilePoly_mul_regular, smul_smul, pow_succ]

theorem tilePoly_surj {R G I : Type*} [Semiring R] [Fintype I]
    {f : I → G} (h : ∀ z, (tilePoly (R := R) f).coeff z ≠ 0) : Function.Surjective f := by
  classical
  intro z
  by_contra hn
  apply h z
  simp only [tilePoly, coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : f i ≠ z := fun he => hn ⟨i, he⟩
  simp [hi]

theorem tijdemanDilation_proved (G : Type*) [AddCommGroup G] [Finite G] :
    TijdemanDilation G := by
  classical
  let : Fintype G := Fintype.ofFinite _
  intro p A B hp hsize ht
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  let R := ZMod p
  let f : A → G := Subtype.val
  let g : B → G := Subtype.val
  let f' : A → G := fun x => p • (x : G)
  let F : A × B → G := fun x => f' x.1 + g x.2
  have hpoly : tilePoly (R := R) f * tilePoly g = tilePoly (id : G → G) := by
    rw [tilePoly_mul]
    ext z
    exact (tilePoly_coeff_of_bijective ht z).trans
      (tilePoly_coeff_of_bijective Function.bijective_id z).symm
  have hpow : tilePoly (R := R) f ^ p = tilePoly f' := by
    unfold tilePoly
    letI instChar : CharP (AddMonoidAlgebra R G) p :=
      charP_of_injective_ringHom (f := singleZeroRingHom (R := R) (M := G))
        (by intro a b h; simpa using congrArg (fun t : AddMonoidAlgebra R G => t.coeff 0) h) p
    rw [sum_pow_char]
    simp [f,f']
  have hpnum : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hprod : tilePoly (R := R) f' * tilePoly g =
      ((Fintype.card A : R) ^ (p-1)) • tilePoly (id : G → G) := by
    calc
      _ = tilePoly (R := R) f ^ (p-1) * (tilePoly f * tilePoly g) := by
        rw [← mul_assoc, ← pow_succ, hpnum, hpow]
      _ = _ := by rw [hpoly, tilePoly_pow_mul_regular]
  have hc : (Fintype.card A : R) ≠ 0 := by
    change (Fintype.card A : ZMod p) ≠ 0
    simpa [ZMod.natCast_eq_zero_iff, Nat.card_eq_fintype_card] using hsize
  have hF : Function.Surjective F := by
    apply tilePoly_surj (R := R)
    intro z
    rw [show tilePoly (R := R) F = tilePoly f' * tilePoly g from
      (tilePoly_mul f' g).symm, hprod]
    rw [coeff_smul_apply, tilePoly_coeff_of_bijective Function.bijective_id]
    simpa using pow_ne_zero (p-1) hc
  have hFbij : Function.Bijective F := by
    let e := Equiv.ofBijective _ ht
    have h := (hF.comp e.symm.surjective).bijective_of_finite
    simpa [Function.comp_def] using h.comp e.bijective
  have hA : Set.InjOn (fun x : G => p • x) A := by
    intro x hx y hy hxy
    obtain ⟨z, _⟩ := ht.2 0
    exact congrArg (fun x : A × B => (x.1 : G))
      (hFbij.1 (show F (⟨x, hx⟩, z.2) = F (⟨y, hy⟩, z.2) by
        change p • x + (z.2 : G) = p • y + (z.2 : G)
        exact congrArg (fun c : G => c + (z.2 : G)) hxy))
  let e := (Equiv.Set.imageOfInjOn (fun x : G => p • x) A hA).prodCongr (Equiv.refl B)
  have he : F ∘ e.symm = tileSum ((fun x : G => p • x) '' A) B := by
    funext z
    have hh := e.apply_symm_apply z
    have hh' := congrArg (fun w : ((fun x : G => p • x) '' A) × B => (w.1 : G)) hh
    change p • (((e.symm z).1 : A) : G) = (z.1 : G) at hh'
    change p • (((e.symm z).1 : A) : G) + (z.2 : G) = (z.1 : G) + (z.2 : G)
    rw [hh']
  rw [← he]
  exact hFbij.comp e.symm.bijective

#print axioms OSP.Fuglede.tijdemanDilation_proved
end OSP.Fuglede
