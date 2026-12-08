import FugledeCharacter
import FugledeRootRing
import FugledeTijdeman
import Mathlib.Algebra.Group.TypeTags.Hom

namespace OSP.Fuglede

def charPair {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (u : Character G) (v : Character H) : Character (G × H) where
  toFun x := u (Multiplicative.ofAdd x.toAdd.1) * v (Multiplicative.ofAdd x.toAdd.2)
  map_one' := by change u 1 * v 1 = _; simp
  map_mul' x y := by
    change u (Multiplicative.ofAdd (x.toAdd.1 + y.toAdd.1)) *
      v (Multiplicative.ofAdd (x.toAdd.2 + y.toAdd.2)) = _
    change u (Multiplicative.ofAdd x.toAdd.1 * Multiplicative.ofAdd y.toAdd.1) *
      v (Multiplicative.ofAdd x.toAdd.2 * Multiplicative.ofAdd y.toAdd.2) = _
    simp only [map_mul]
    ac_rfl

def dualProduct (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    Additive (Character (G × H)) ≃+
    Additive (Character G) × Additive (Character H) where
  toFun χ := (Additive.ofMul (charLeft χ.toMul),Additive.ofMul (charRight χ.toMul))
  invFun χ := Additive.ofMul (charPair χ.1.toMul χ.2.toMul)
  left_inv χ := by
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro z
    apply Units.ext
    exact (charValue_prod χ.toMul z.toAdd).symm
  right_inv χ := by
    apply Prod.ext
    · apply Additive.toMul.injective
      apply MonoidHom.ext
      intro z
      change χ.1.toMul z * χ.2.toMul 1 = χ.1.toMul z
      simp
    · apply Additive.toMul.injective
      apply MonoidHom.ext
      intro z
      change χ.1.toMul 1 * χ.2.toMul z = χ.2.toMul z
      simp
  map_add' χ ψ := by
    rfl

theorem zmod_nsmul_zero (n : ℕ) (x : ZMod n) : n • x = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem dual_zmod_nsmul_zero (n : ℕ) (χ : Additive (Character (ZMod n))) :
    n • χ = 0 := by
  apply Additive.toMul.injective
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change (((χ.toMul ^ n) x : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ)
  simpa [charValue] using charValue_order χ.toMul n (zmod_nsmul_zero n) x.toAdd

theorem zmod_character_card (n : ℕ) [NeZero n] :
    Nat.card (Additive (Character (ZMod n))) = n := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  let g : Additive (Character (ZMod n)) → ℂ := fun χ => charValue χ.toMul 1
  have hinj : Function.Injective g := by
    intro a b h
    apply Additive.toMul.injective
    apply MonoidHom.ext
    intro k
    apply Units.ext
    change charValue a.toMul k.toAdd = charValue b.toMul k.toAdd
    rw [charValue_of_zmod a.toMul k.toAdd,charValue_of_zmod b.toMul k.toAdd]
    exact congrArg (fun z : ℂ => z^k.toAdd.val) h
  let Z := {z : ℂ // z^n = 1}
  let F : Additive (Character (ZMod n)) → Z :=
    fun χ => ⟨g χ,charValue_order _ _ (zmod_nsmul_zero n) _⟩
  have hFb : Function.Bijective F := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), ?_⟩
    intro v
    have hne : v.val ≠ 0 := by
      intro hz
      have hv := v.property
      rw [hz,zero_pow (NeZero.ne n)] at hv
      exact zero_ne_one hv
    let u : ℂˣ := Units.mk0 v.val hne
    let zu := Additive.ofMul u
    let α : ℤ →+ Additive ℂˣ := zmultiplesHom (Additive ℂˣ) zu
    have hα : α n = 0 := by
      change Additive.ofMul (u ^ (n : ℤ)) = 0
      apply Additive.toMul.injective
      apply Units.ext
      simpa [u] using v.property
    let f := ZMod.lift n ⟨α,hα⟩
    refine ⟨Additive.ofMul f.toMultiplicativeLeft, ?_⟩
    apply Subtype.ext
    change ((f 1).toMul : ℂ) = v.val
    have hv := ZMod.lift_coe n ⟨α,hα⟩ (1 : ℤ)
    simpa [f,α,zu,u] using congrArg (fun x : Additive ℂˣ => (x.toMul : ℂ)) hv
  have hCard : Nat.card Z = n := by
    let g : Fin n → Z := fun i => ⟨ζ^i.val,by rw [←pow_mul, mul_comm,pow_mul,hζ.pow_eq_one,one_pow]⟩
    have hb : Function.Bijective g := by
      constructor
      · intro i j hij
        apply Fin.ext
        exact hζ.pow_inj i.isLt j.isLt (congrArg Subtype.val hij)
      · intro z
        obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one z.property
        exact ⟨⟨i,hi⟩,Subtype.ext he⟩
    rw [← Nat.card_congr (Equiv.ofBijective g hb)]
    simp
  rw [Nat.card_congr (Equiv.ofBijective F hFb),hCard]

#print axioms dualProduct
#print axioms zmod_character_card
#print axioms dual_zmod_nsmul_zero
end OSP.Fuglede

