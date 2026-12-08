import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Set.Function
import Mathlib.GroupTheory.OrderOfElement

namespace OSP.Fuglede

def tileSum {G : Type*} [Add G] (A B : Set G) (x : A × B) : G :=
  (x.1 : G) + (x.2 : G)

def Tiles {G : Type*} [Add G] (A : Set G) : Prop :=
  ∃ B : Set G, Function.Bijective (tileSum A B)

theorem tiles_addEquiv {G K : Type*} [Add G] [Add K] (e : G ≃+ K)
    (A : Set G) (h : Tiles A) : Tiles (e '' A) := by
  rcases h with ⟨B, hB⟩
  refine ⟨e '' B, ?_⟩
  let E := (e.toEquiv.image A).prodCongr (e.toEquiv.image B)
  have he : tileSum (e '' A) (e '' B) ∘ E = e ∘ tileSum A B := by
    funext x
    simp [E, tileSum, Equiv.image]
  rw [← Equiv.bijective_comp E]
  exact he ▸ e.bijective.comp hB

theorem tiles_addEquiv_iff {G K : Type*} [Add G] [Add K] (e : G ≃+ K)
    (A : Set G) : Tiles (e '' A) ↔ Tiles A := by
  constructor
  · intro h
    have h' := tiles_addEquiv e.symm (e '' A) h
    simpa [Set.image_image] using h'
  · exact tiles_addEquiv e A

theorem tiles_prod_of_tiles_projection {H P : Type*} [AddGroup H] [AddGroup P]
    (A : Set (H × P)) (hproj : Set.InjOn Prod.fst A)
    (h : Tiles (Prod.fst '' A)) : Tiles A := by
  rcases h with ⟨B, hB⟩
  let C : Set (H × P) := {x | x.1 ∈ B}
  let f : A ≃ Prod.fst '' A := Equiv.Set.imageOfInjOn Prod.fst A hproj
  refine ⟨C, ?_, ?_⟩
  · intro x y hxy
    have hh : tileSum (Prod.fst '' A) B (f x.1, ⟨(x.2 : H × P).1, x.2.property⟩) =
        tileSum (Prod.fst '' A) B (f y.1, ⟨(y.2 : H × P).1, y.2.property⟩) :=
      congrArg Prod.fst hxy
    have hh := hB.1 hh
    have hx : x.1 = y.1 := f.injective (congrArg Prod.fst hh)
    have hc₁ := congrArg (fun x : (Prod.fst '' A) × B => ((x.2 : B) : H)) hh
    have hc₂ : (x.2 : H × P).2 = (y.2 : H × P).2 := by
      have hh₂ := congrArg Prod.snd hxy
      change (x.1 : H × P).2 + (x.2 : H × P).2 =
        (y.1 : H × P).2 + (y.2 : H × P).2 at hh₂
      rw [hx] at hh₂
      exact add_left_cancel hh₂
    exact Prod.ext hx (Subtype.ext (Prod.ext hc₁ hc₂))
  · intro z
    obtain ⟨⟨a,b⟩,hab⟩ := hB.2 z.1
    let x := f.symm a
    refine ⟨(x, ⟨((b : H), -(x : H × P).2 + z.2), b.property⟩), ?_⟩
    have hx : (x : H × P).1 = (a : H) :=
      congrArg (fun y : Prod.fst '' A => (y : H)) (f.apply_symm_apply a)
    exact Prod.ext (show (x : H × P).1 + (b : H) = z.1 by rw [hx]; exact hab)
      (show (x : H × P).2 + (-(x : H × P).2 + z.2) = z.2 by simp)

theorem tiles_projection_of_zero_slice {H P : Type*} [AddGroup H] [AddGroup P]
    (A : Set (H × P)) (hzero : ∀ x ∈ A, x.2 = 0)
    (h : Tiles A) : Tiles (Prod.fst '' A) := by
  rcases h with ⟨B, hB⟩
  let C : Set H := {x | (x, (0 : P)) ∈ B}
  let f : A ≃ Prod.fst '' A := Equiv.Set.imageOfInjOn Prod.fst A (by
    intro x hx y hy hxy
    exact Prod.ext hxy ((hzero x hx).trans (hzero y hy).symm))
  let g : C → B := fun x => ⟨((x : H), 0), x.property⟩
  refine ⟨C, ?_, ?_⟩
  · intro x y he
    have hh : tileSum A B (f.symm x.1, g x.2) = tileSum A B (f.symm y.1, g y.2) := by
      apply Prod.ext
      · have hx := congrArg (fun x : Prod.fst '' A => (x : H)) (f.apply_symm_apply x.1)
        have hy := congrArg (fun x : Prod.fst '' A => (x : H)) (f.apply_symm_apply y.1)
        change ((f.symm x.1 : A) : H × P).1 + (x.2 : H) =
          ((f.symm y.1 : A) : H × P).1 + (y.2 : H)
        change ((f.symm x.1 : A) : H × P).1 = (x.1 : H) at hx
        change ((f.symm y.1 : A) : H × P).1 = (y.1 : H) at hy
        rwa [hx, hy]
      · change ((f.symm x.1 : A) : H × P).2 + 0 =
          ((f.symm y.1 : A) : H × P).2 + 0
        rw [hzero _ (f.symm x.1).property, hzero _ (f.symm y.1).property]
    have hh := hB.1 hh
    refine Prod.ext (f.symm.injective (congrArg Prod.fst hh)) (Subtype.ext ?_)
    exact congrArg (fun z : A × B => (z.2 : H × P).1) hh
  · intro z
    obtain ⟨⟨a,b⟩,hab⟩ := hB.2 (z,0)
    have hb : (b : H × P).2 = 0 := by
      have hb := congrArg Prod.snd hab
      change (a : H × P).2 + (b : H × P).2 = 0 at hb
      rwa [hzero _ a.property, zero_add] at hb
    have hb' : ((b : H × P).1, (0 : P)) ∈ B := by
      have heb : ((b : H × P).1, (0 : P)) = (b : H × P) := Prod.ext rfl hb.symm
      rw [heb]
      exact b.property
    exact ⟨(f a, ⟨(b : H × P).1, hb'⟩), congrArg Prod.fst hab⟩


/-- The finite abelian form of Tijdeman's dilation lemma. It keeps the original
complement, so in particular it keeps the cardinality of the dilated set. -/
def TijdemanDilation (G : Type*) [AddCommGroup G] [Finite G] : Prop :=
  ∀ (p : ℕ) (A B : Set G), p.Prime → ¬ p ∣ Nat.card A →
    Function.Bijective (tileSum A B) →
    Function.Bijective (tileSum ((fun x : G => p • x) '' A) B)

theorem tileDilationPow {G : Type*} [AddCommGroup G] [Finite G]
    (hd : TijdemanDilation G) {p : ℕ} (hp : p.Prime) (a : ℕ)
    (A B : Set G) (hsize : ¬ p ∣ Nat.card A)
    (ht : Function.Bijective (tileSum A B)) :
    Function.Bijective (tileSum ((fun x : G => p ^ a • x) '' A) B) := by
  induction a with
  | zero =>
    rw [pow_zero, show (fun x : G => (1 : ℕ) • x) = id from by funext x; exact one_nsmul x, Set.image_id]
    exact ht
  | succ a ih =>
    let A' := (fun x : G => p ^ a • x) '' A
    change Function.Bijective (tileSum A' B) at ih
    have hcard (X : Set G) (h : Function.Bijective (tileSum X B)) :
        Nat.card X * Nat.card B = Nat.card G := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective _ h)
    have hBpos : 0 < Nat.card B := by
      obtain ⟨z, _⟩ := ht.2 0
      let : Nonempty B := ⟨z.2⟩
      exact Nat.card_pos
    have heq : Nat.card A' = Nat.card A :=
      Nat.eq_of_mul_eq_mul_right hBpos ((hcard A' ih).trans (hcard A ht).symm)
    have hh := hd p A' B hp (fun h => hsize (heq ▸ h)) ih
    have hImg : (fun x : G => p • x) '' A' = (fun x : G => p ^ (a+1) • x) '' A := by
      rw [show A' = _ from rfl, Set.image_image, pow_succ']
      congr 1
      funext x
      rw [← mul_nsmul, Nat.mul_comm]
    rwa [hImg] at hh

theorem tiles_prod_iff_tiles_projection {H P : Type*} [AddCommGroup H]
    [AddCommGroup P] [Finite H] [Finite P]
    (A : Set (H × P)) (hproj : Set.InjOn Prod.fst A)
    {p : ℕ} (hp : p.Prime) (a : ℕ) (hsize : ¬ p ∣ Nat.card A)
    (hcop : (Nat.card H).Coprime (p ^ a)) (hzero : ∀ x : P, p ^ a • x = 0)
    (hd : TijdemanDilation (H × P)) :
    Tiles A ↔ Tiles (Prod.fst '' A) := by
  refine ⟨?_, tiles_prod_of_tiles_projection A hproj⟩
  intro h
  obtain ⟨B, ht⟩ := h
  let A' := (fun x : H × P => p ^ a • x) '' A
  have ht' : Tiles A' := ⟨B, tileDilationPow hd hp a A B hsize ht⟩
  have hA' : ∀ x ∈ A', x.2 = 0 := by
    rintro x ⟨y, _, rfl⟩
    exact hzero y.2
  have htH := tiles_projection_of_zero_slice A' hA' ht'
  let e : H ≃+ H := AddEquiv.ofBijective
    ({ toFun := fun x => p ^ a • x,
       map_zero' := nsmul_zero _,
       map_add' := fun x y => nsmul_add x y _ } : H →+ H)
    hcop.nsmul_right_bijective
  have he : Prod.fst '' A' = e '' (Prod.fst '' A) := by
    rw [show A' = _ from rfl, Set.image_image, Set.image_image]
    rfl
  exact (tiles_addEquiv_iff e _).mp (he ▸ htH)

#print axioms OSP.Fuglede.tiles_prod_iff_tiles_projection

end OSP.Fuglede
