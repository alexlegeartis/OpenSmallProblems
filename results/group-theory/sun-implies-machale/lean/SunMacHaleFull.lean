import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring
set_option linter.style.haveILetI false

namespace OSP.SunMacHale
variable {F : Type} [Field F]

structure Aff (H : Subgroup Fˣ) where
  v : F
  a : H

variable {H : Subgroup Fˣ}
def scalar (a : H) : F := (a.val : F)
@[simp] theorem scalar_one : scalar (1 : H) = 1 := rfl
@[simp] theorem scalar_mul (a b : H) : scalar (a*b) = scalar a * scalar b := rfl
theorem scalar_inj : Function.Injective (scalar (H:=H)) := fun _ _ h => Subtype.ext (Units.ext h)
@[simp] theorem scalar_inv_mul (a : H) : scalar a⁻¹ * scalar a = 1 := by
  rw [← scalar_mul, inv_mul_cancel, scalar_one]

@[ext] theorem Aff.ext' {x y : Aff H} (hv : x.v = y.v) (ha : x.a = y.a) : x = y := by
  cases x; cases y; congr

instance : Group (Aff H) where
  mul x y := ⟨x.v + scalar x.a * y.v, x.a*y.a⟩
  one := ⟨0,1⟩
  inv x := ⟨-(scalar x.a⁻¹ * x.v), x.a⁻¹⟩
  mul_assoc x y z := Aff.ext' (by change x.v + scalar x.a * y.v + scalar (x.a*y.a)*z.v = x.v + scalar x.a * (y.v + scalar y.a*z.v); simp only [scalar_mul]; ring) (mul_assoc _ _ _)
  one_mul x := Aff.ext' (by change 0 + scalar (1:H)*x.v = x.v; simp) (one_mul _)
  mul_one x := Aff.ext' (by change x.v + scalar x.a*0 = x.v; simp) (mul_one _)
  inv_mul_cancel x := Aff.ext' (by change -(scalar x.a⁻¹*x.v) + scalar x.a⁻¹*x.v = 0; simp) (inv_mul_cancel _)

def underlying : Aff H ≃ F × H where
  toFun x := (x.v,x.a)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite F] [Finite H] : Finite (Aff H) := Finite.of_injective underlying underlying.injective

theorem conj_eqn (x y : Aff H) : IsConj x y ↔
    x.a = y.a ∧ ∃ b : H, ∃ w : F, w + scalar b*x.v = y.v + scalar y.a*w := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c,h⟩
    have e : c*x = y*c := (mul_inv_eq_iff_eq_mul).mp h
    have ea : c.a*x.a = y.a*c.a := congrArg Aff.a e
    rw [mul_comm y.a c.a] at ea
    exact ⟨mul_left_cancel ea, c.a,c.v,congrArg Aff.v e⟩
  · rintro ⟨ha,b,w,hw⟩
    let c : Aff H := ⟨w,b⟩
    refine ⟨c,(mul_inv_eq_iff_eq_mul).mpr ?_⟩
    exact Aff.ext' hw (by change b*x.a = y.a*b; rw [ha,mul_comm])
noncomputable def label (x : Aff H) : H ⊕ (Fˣ ⧸ H) := by
  classical
  exact if h : x.a = 1 ∧ x.v ≠ 0 then Sum.inr (QuotientGroup.mk (Units.mk0 x.v h.2))
  else Sum.inl x.a

theorem conj_regular (x y : Aff H) (ha : x.a = y.a) (h : y.a ≠ 1) : IsConj x y := by
  have hn : scalar y.a ≠ 1 := fun e => h (scalar_inj (e.trans scalar_one.symm))
  have hd : 1 - scalar y.a ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  refine (conj_eqn _ _).2 ⟨ha,1,(y.v-x.v)/(1-scalar y.a),?_⟩
  rw [scalar_one, one_mul]
  have he := div_mul_cancel₀ (y.v-x.v) hd
  rw [mul_sub, mul_one] at he
  rw [mul_comm (scalar y.a) _]
  exact sub_eq_sub_iff_add_eq_add.mp (by rw [he])

theorem kernel_conj (x y : Aff H) (hx : x.a=1) (hy : y.a=1) :
    IsConj x y ↔ ∃ b : H, scalar b*x.v = y.v := by
  rw [conj_eqn]
  simp only [hx,hy,scalar_one,one_mul,true_and]
  constructor
  · rintro ⟨b,w,hw⟩
    exact ⟨b,add_left_cancel (hw.trans (add_comm _ _))⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,0,by simp [hb]⟩

theorem same_label (x y : Aff H) : label x = label y ↔ IsConj x y := by
  classical
  by_cases hx : x.a=1
  · by_cases hy : y.a=1
    · rw [kernel_conj _ _ hx hy]
      by_cases hz : x.v=0
      · by_cases hw : y.v=0
        · simp [label,hx,hy,hz,hw]
        · simp [label,hx,hy,hz,hw,Ne.symm hw]
      · by_cases hw : y.v=0
        · simp [label,hx,hy,hz,hw,scalar,Units.ne_zero]
        · simp only [label,hx,hy,hz,hw,ne_eq,not_false_eq_true,and_self,dite_true,
            Sum.inr.injEq,QuotientGroup.eq]
          constructor
          · intro h
            refine ⟨⟨_,h⟩,?_⟩
            change ((((Units.mk0 x.v hz)⁻¹ * Units.mk0 y.v hw : Fˣ) * Units.mk0 x.v hz : Fˣ) : F) = y.v
            rw [mul_comm ((Units.mk0 x.v hz)⁻¹) _,mul_assoc,inv_mul_cancel,mul_one]
            rfl
          · rintro ⟨b,hb⟩
            have he : (Units.mk0 y.v hw : Fˣ) = b.val * Units.mk0 x.v hz := Units.ext hb.symm
            rw [he,mul_comm b.val _,←mul_assoc,inv_mul_cancel,one_mul]
            exact b.property
    · constructor
      · by_cases hz : x.v=0 <;> simp [label,hx,hy,hz,Ne.symm hy]
      · intro h
        exact (hy ((conj_eqn _ _).mp h |>.1.symm.trans hx)).elim
  · by_cases hy : y.a=1
    · constructor
      · by_cases hw : y.v=0 <;> simp [label,hx,hy,hw]
      · intro h
        exact (hx ((conj_eqn _ _).mp h |>.1.trans hy)).elim
    · simp only [label,hx,hy,false_and,dite_false,Sum.inl.injEq]
      exact ⟨fun h => conj_regular _ _ h hy,fun h => ((conj_eqn _ _).mp h).1⟩

noncomputable def classesEquiv : ConjClasses (Aff H) ≃ H ⊕ (Fˣ ⧸ H) := by
  classical
  let f : ConjClasses (Aff H) → H ⊕ (Fˣ ⧸ H) :=
    Quotient.lift label fun _ _ h => (same_label _ _).2 h
  apply Equiv.ofBijective f
  constructor
  · intro a b
    obtain ⟨x,rfl⟩ := ConjClasses.exists_rep a
    obtain ⟨y,rfl⟩ := ConjClasses.exists_rep b
    exact fun h => ConjClasses.mk_eq_mk_iff_isConj.mpr ((same_label _ _).mp h)
  · intro z
    cases z with
    | inl a =>
      refine ⟨ConjClasses.mk ⟨0,a⟩,?_⟩
      change label ⟨0,a⟩ = _
      simp [label]
    | inr b =>
      obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective b
      refine ⟨ConjClasses.mk ⟨(v:F),1⟩,?_⟩
      change label ⟨(v:F),1⟩ = _
      simp [label,Units.ne_zero]

def linearPart : Aff H →* H where
  toFun := Aff.a
  map_one' := rfl
  map_mul' _ _ := rfl

def zeroSection : H →* Aff H where
  toFun a := ⟨0,a⟩
  map_one' := rfl
  map_mul' a b := Aff.ext' (by change 0 = 0 + scalar a * 0; simp) rfl

theorem splitProjection (a : H) : linearPart (zeroSection a) = a := rfl

def translations : (linearPart (H:=H)).ker ≃ F where
  toFun t := t.val.v
  invFun v := ⟨⟨v,1⟩,rfl⟩
  left_inv t := by
    apply Subtype.ext
    exact Aff.ext' rfl t.property.symm
  right_inv _ := rfl

theorem affineClassCount [Finite F] [Finite Fˣ] :
    Nat.card (ConjClasses (Aff H)) = Nat.card H + H.index := by
  rw [Nat.card_congr (classesEquiv (H:=H)), Nat.card_sum, Subgroup.index_eq_card]

theorem affineNoncomm (a : H) (h : a ≠ 1) :
    ∃ x y : Aff H, x*y ≠ y*x := by
  refine ⟨⟨0,a⟩,⟨1,1⟩,?_⟩
  intro he
  apply h
  apply scalar_inj
  have e := congrArg Aff.v he
  change 0 + scalar a * 1 = 1 + scalar (1:H) * 0 at e
  simpa using e

end OSP.SunMacHale
/- Sun 2009, Conjecture 3.4(i), arXiv:0803.3737v7 p. 11.
   MacHale 2022, Kourovka #20.51; arXiv:1401.0300v51 p. 165.
   Arithmetic reduction from OpenSmallProblems, sun-implies-machale. -/
namespace OSP.SunMacHale

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ i : Fin p, 2 ≤ i.val → p % i.val ≠ 0

def exceptional (r : Nat) : List Nat :=
  if r = 1 then [3,9,21,27,45,51,87,105,135,141,189,225,273,321,327,471,525,627,741,861,
    975,1197,1461,1557,1785,2151,12285,13575,20997,49755]
  else [57,111,297,357,429,615,723,765,1185,1407,2925,3597,4857,5385,5397]

def sunInput : Prop := ∀ n r : Nat, 1 < n → n % 2 = 1 → (r = 1 ∨ r = 3) →
  (exceptional r).contains n = false →
  ∃ p : Nat, ∃ x : Int, prime p ∧ p % 4 = r ∧ (n : Int) = (p : Int) + x * (x+1)

def argument (u : Nat) : Nat := u * (u+1) + 1
def residue (u : Nat) : Nat := if (2*u+1)%4 = 1 then 3 else 1

private theorem pronic_odd (u : Nat) : argument u % 2 = 1 := by
  unfold argument
  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod u 1 2]
  have h : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases h with hh | hh <;> rw [hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bounded_screen (u : Nat) (hu : 2 ≤ u) (ht : u ≠ 10) (hb : u < 224) :
    (exceptional (residue u)).contains (argument u) = false := by
  all_goals
    by_cases h0 : u < 16
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 0 → i.val + 0 ≠ 10 →
          (exceptional (residue (i.val + 0))).contains (argument (i.val + 0)) = false := by decide
      have he : u - 0 + 0 = u := by omega
      have hh := hscreen ⟨u - 0, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h1 : u < 32
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 16 → i.val + 16 ≠ 10 →
          (exceptional (residue (i.val + 16))).contains (argument (i.val + 16)) = false := by decide
      have he : u - 16 + 16 = u := by omega
      have hh := hscreen ⟨u - 16, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h2 : u < 48
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 32 → i.val + 32 ≠ 10 →
          (exceptional (residue (i.val + 32))).contains (argument (i.val + 32)) = false := by decide
      have he : u - 32 + 32 = u := by omega
      have hh := hscreen ⟨u - 32, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h3 : u < 64
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 48 → i.val + 48 ≠ 10 →
          (exceptional (residue (i.val + 48))).contains (argument (i.val + 48)) = false := by decide
      have he : u - 48 + 48 = u := by omega
      have hh := hscreen ⟨u - 48, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h4 : u < 80
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 64 → i.val + 64 ≠ 10 →
          (exceptional (residue (i.val + 64))).contains (argument (i.val + 64)) = false := by decide
      have he : u - 64 + 64 = u := by omega
      have hh := hscreen ⟨u - 64, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h5 : u < 96
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 80 → i.val + 80 ≠ 10 →
          (exceptional (residue (i.val + 80))).contains (argument (i.val + 80)) = false := by decide
      have he : u - 80 + 80 = u := by omega
      have hh := hscreen ⟨u - 80, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h6 : u < 112
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 96 → i.val + 96 ≠ 10 →
          (exceptional (residue (i.val + 96))).contains (argument (i.val + 96)) = false := by decide
      have he : u - 96 + 96 = u := by omega
      have hh := hscreen ⟨u - 96, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h7 : u < 128
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 112 → i.val + 112 ≠ 10 →
          (exceptional (residue (i.val + 112))).contains (argument (i.val + 112)) = false := by decide
      have he : u - 112 + 112 = u := by omega
      have hh := hscreen ⟨u - 112, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h8 : u < 144
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 128 → i.val + 128 ≠ 10 →
          (exceptional (residue (i.val + 128))).contains (argument (i.val + 128)) = false := by decide
      have he : u - 128 + 128 = u := by omega
      have hh := hscreen ⟨u - 128, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h9 : u < 160
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 144 → i.val + 144 ≠ 10 →
          (exceptional (residue (i.val + 144))).contains (argument (i.val + 144)) = false := by decide
      have he : u - 144 + 144 = u := by omega
      have hh := hscreen ⟨u - 144, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h10 : u < 176
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 160 → i.val + 160 ≠ 10 →
          (exceptional (residue (i.val + 160))).contains (argument (i.val + 160)) = false := by decide
      have he : u - 160 + 160 = u := by omega
      have hh := hscreen ⟨u - 160, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h11 : u < 192
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 176 → i.val + 176 ≠ 10 →
          (exceptional (residue (i.val + 176))).contains (argument (i.val + 176)) = false := by decide
      have he : u - 176 + 176 = u := by omega
      have hh := hscreen ⟨u - 176, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h12 : u < 208
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 192 → i.val + 192 ≠ 10 →
          (exceptional (residue (i.val + 192))).contains (argument (i.val + 192)) = false := by decide
      have he : u - 192 + 192 = u := by omega
      have hh := hscreen ⟨u - 192, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h13 : u < 224
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 208 → i.val + 208 ≠ 10 →
          (exceptional (residue (i.val + 208))).contains (argument (i.val + 208)) = false := by decide
      have he : u - 208 + 208 = u := by omega
      have hh := hscreen ⟨u - 208, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    omega

private theorem list_cap (r n : Nat) (h : (exceptional r).contains n = true) : n ≤ 49755 := by
  have hh : (exceptional r).all (fun n => decide (n ≤ 49755)) = true := by
    by_cases hr : r = 1 <;> simp only [exceptional, hr, if_true, if_false] <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh _ (List.contains_iff_mem.mp h))

private theorem not_exception (u : Nat) (hu : 2 ≤ u) (ht : u ≠ 10) :
    (exceptional (residue u)).contains (argument u) = false := by
  by_cases h : u < 224
  · exact bounded_screen u hu ht h
  · cases he : (exceptional (residue u)).contains (argument u) with
    | false => rfl
    | true =>
      have hc := list_cap _ _ he
      have hm : 224*225 ≤ u*(u+1) := Nat.mul_le_mul (by omega) (by omega)
      unfold argument at hc
      omega

private theorem mono_pronic {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*(a+1) ≤ b*(b+1) := by
  exact Int.mul_le_mul hab (by omega) (by omega) (by omega)

private theorem prime109 : prime 109 := by
  refine ⟨by decide, ?_⟩
  intro i hi
  have hbig := i.isLt
  all_goals
    by_cases h0 : i.val < 16
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 0 → a.val + 0 < 109 → 109 % (a.val + 0) ≠ 0 := by decide
      have he : i.val - 0 + 0 = i.val := by omega
      have hh := hscreen ⟨i.val - 0, by omega⟩ (by simpa [he] using hi) (by simp [i.isLt])
      simpa [he] using hh
    by_cases h1 : i.val < 32
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 16 → a.val + 16 < 109 → 109 % (a.val + 16) ≠ 0 := by decide
      have he : i.val - 16 + 16 = i.val := by omega
      have hh := hscreen ⟨i.val - 16, by omega⟩ (by simpa [he] using hi) (by simp [he, i.isLt])
      simpa [he] using hh
    by_cases h2 : i.val < 48
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 32 → a.val + 32 < 109 → 109 % (a.val + 32) ≠ 0 := by decide
      have he : i.val - 32 + 32 = i.val := by omega
      have hh := hscreen ⟨i.val - 32, by omega⟩ (by simpa [he] using hi) (by simp [he, i.isLt])
      simpa [he] using hh
    by_cases h3 : i.val < 64
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 48 → a.val + 48 < 109 → 109 % (a.val + 48) ≠ 0 := by decide
      have he : i.val - 48 + 48 = i.val := by omega
      have hh := hscreen ⟨i.val - 48, by omega⟩ (by simpa [he] using hi) (by simp [he, i.isLt])
      simpa [he] using hh
    by_cases h4 : i.val < 80
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 64 → a.val + 64 < 109 → 109 % (a.val + 64) ≠ 0 := by decide
      have he : i.val - 64 + 64 = i.val := by omega
      have hh := hscreen ⟨i.val - 64, by omega⟩ (by simpa [he] using hi) (by simp [he, i.isLt])
      simpa [he] using hh
    by_cases h5 : i.val < 96
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 80 → a.val + 80 < 109 → 109 % (a.val + 80) ≠ 0 := by decide
      have he : i.val - 80 + 80 = i.val := by omega
      have hh := hscreen ⟨i.val - 80, by omega⟩ (by simpa [he] using hi) (by simp [he, i.isLt])
      simpa [he] using hh
    by_cases h6 : i.val < 112
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 96 → a.val + 96 < 109 → 109 % (a.val + 96) ≠ 0 := by decide
      have he : i.val - 96 + 96 = i.val := by omega
      have hh := hscreen ⟨i.val - 96, by omega⟩ (by simpa [he] using hi) (by simp [he, i.isLt])
      simpa [he] using hh
    omega

/-- The arithmetic output: parameters for a prime-kernel, cyclic-complement
semidirect product with class count 2u+1. The exceptional target 21 is handled
with (p,m,k)=(109,9,12), by a kernel-checked finite primality test. -/
theorem sun_parameters (S : sunInput) (u : Nat) (hu : 2 ≤ u) :
    ∃ p m k : Nat, prime p ∧ p%2 = 1 ∧ 3 ≤ m ∧ m%2 = 1 ∧
      p = m*k+1 ∧ m+k = 2*u+1 := by
  by_cases ht : u = 10
  · subst u
    exact ⟨109,9,12,prime109,by decide,by decide,by decide,by decide,by decide⟩
  have hsmall : 1 < argument u := by
    have hh : 2*3 ≤ u*(u+1) := Nat.mul_le_mul hu (by omega)
    unfold argument; omega
  have hr : residue u = 1 ∨ residue u = 3 := by
    unfold residue; split <;> simp
  obtain ⟨p,x,hp,hres,heq⟩ := S _ _ hsmall (pronic_odd u) hr (not_exception u hu ht)
  have hp2 := hp.1
  have hpn : p ≠ 2*u+1 := by
    intro h
    rw [h] at hres
    unfold residue at hres
    split at hres <;> omega
  have hpOdd : p % 2 = 1 := by rcases hr with h | h <;> rw [h] at hres <;> omega
  let w : Int := if 0 ≤ x then x else -x-1
  have hw : 0 ≤ w := by unfold w; split <;> omega
  have hpr : w*(w+1) = x*(x+1) := by
    unfold w
    split
    · rfl
    · have h : -x-1+1 = -x := by omega
      rw [h, Int.sub_mul, Int.neg_mul_neg, Int.one_mul, Int.mul_add, Int.mul_one]
      omega
  let U : Int := u
  have he : U*(U+1)+1 = (p : Int) + w*(w+1) := by
    rw [hpr]; simpa [argument,U] using heq
  have hW : w < U := by
    apply Int.lt_of_not_ge
    intro h
    have hn : 0 ≤ U := by omega
    have hm := mono_pronic hn h
    omega
  have hw1 : w ≠ U-1 := by
    intro h
    rw [h] at he
    rw [show U-1+1 = U by omega, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one] at he
    apply hpn
    dsimp [U] at he
    omega
  let a : Int := U-w
  let b : Int := U+w+1
  have ha : 2 ≤ a := by unfold a; omega
  have hb : 2 ≤ b := by unfold b U; omega
  have hab : a+b = 2*(u:Int)+1 := by unfold a b U; omega
  have hprod : (p : Int) = a*b+1 := by
    unfold a b
    simp only [Int.sub_mul, Int.mul_add, Int.mul_one] at *
    rw [Int.mul_comm w U]
    omega
  let A := a.toNat
  let B := b.toNat
  have hA : (A : Int) = a := Int.toNat_of_nonneg (by omega)
  have hB : (B : Int) = b := Int.toNat_of_nonneg (by omega)
  have hsum : A+B = 2*u+1 := by omega
  have hmul : p = A*B+1 := by
    have hh : (p:Int) = ((A*B+1 : Nat):Int) := by simpa [hA,hB] using hprod
    omega
  by_cases hodd : A%2 = 1
  · exact ⟨p,A,B,hp,hpOdd,by omega,hodd,hmul,hsum⟩
  · refine ⟨p,B,A,hp,hpOdd,by omega,by omega,?_,by omega⟩
    simpa [Nat.mul_comm] using hmul

/-- Use the standard semidirect-product class-count assertion as an explicit
library input. The reduction does not prove that group-theoretic formula. -/
theorem sun_implies_spectrum (R : Nat → Prop) (S : sunInput)
    (semidirect : ∀ p m k, prime p → p%2 = 1 → 3 ≤ m → m%2 = 1 → p = m*k+1 → R (m+k))
    (t : Nat) (ht : 3 < t) (hodd : t % 2 = 1) : R t := by
  let u := t/2
  have hu : 2 ≤ u := by omega
  obtain ⟨p,m,k,hp,hpo,hm,hmo,hpk,hs⟩ := sun_parameters S u hu
  have he : m+k = t := by omega
  exact he ▸ semidirect p m k hp hpo hm hmo hpk

end OSP.SunMacHale
namespace OSP.SunMacHale

theorem prime_iff_natPrime {p : ℕ} : prime p ↔ p.Prime := by
  change (2 ≤ p ∧ ∀ i : Fin p, 2 ≤ i.val → p % i.val ≠ 0) ↔ _
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2,h⟩
    refine ⟨h2,?_⟩
    intro m hm hd
    by_contra h1
    have hm0 : m ≠ 0 := by
      intro hh
      subst m
      exact (show p ≠ 0 by omega) (Nat.zero_dvd.mp hd)
    exact h ⟨m,hm⟩ (show 2 ≤ m by omega) (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2,h⟩
    exact ⟨h2,fun i hi hdiv => by have := h _ i.isLt (Nat.dvd_of_mod_eq_zero hdiv); omega⟩

def SunConjecture : Prop := ∀ n r : ℕ, 1 < n → Odd n → (r = 1 ∨ r = 3) →
  n ∉ exceptional r →
  ∃ p : ℕ, ∃ x : ℤ, p.Prime ∧ p % 4 = r ∧ (n : ℤ) = (p : ℤ) + x*(x+1)

theorem sunConjecture_iff : SunConjecture ↔ sunInput := by
  unfold SunConjecture sunInput
  simp only [Nat.odd_iff, ← prime_iff_natPrime]
  constructor <;> intro S n r hn ho hr he <;> apply S n r hn ho hr
  · intro h
    have := List.contains_iff_mem.mpr h
    rw [this] at he
    contradiction
  · cases h : (exceptional r).contains n
    · rfl
    · exact (he (List.contains_iff_mem.mp h)).elim

/-- The linear-scalar subgroup has order m; the associated affine group has order p*m. -/
theorem affine_of_parameters (p m k : ℕ) (hp : p.Prime) (hm : 3 ≤ m)
    (hpk : p = m*k+1) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ H : Subgroup (ZMod p)ˣ,
      IsCyclic H ∧ Nat.card H = m ∧ Nat.card (Aff H) = p*m ∧
      (∃ x y : Aff H, x*y ≠ y*x) ∧ Nat.card (ConjClasses (Aff H)) = m+k := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hF : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hU : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
  have hnum : p-1 = m*k := by omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [hU,hnum] at hg
  have hpos : orderOf g ≠ 0 := by rw [hg,←hnum]; have := hp.two_le; omega
  have hd : m ∣ orderOf g := ⟨k,hg⟩
  let a := g ^ (orderOf g / m)
  let H := Subgroup.zpowers a
  have ha : orderOf a = m := orderOf_pow_orderOf_div hpos hd
  have hcard : Nat.card H = m := (Nat.card_zpowers a).trans ha
  have hindex : H.index = k := by
    have hi := H.card_mul_index
    rw [hcard,hU,hnum] at hi
    exact Nat.mul_left_cancel (by omega) hi
  have hn : (⟨a,Subgroup.mem_zpowers a⟩ : H) ≠ 1 := by
    intro he
    have hval : a = 1 := congrArg Subtype.val he
    rw [hval,orderOf_one] at ha
    omega
  refine ⟨H,inferInstance,hcard,?_,affineNoncomm _ hn,?_⟩
  · rw [Nat.card_congr (underlying (H:=H)), Nat.card_prod,hF,hcard]
  · rw [affineClassCount,hcard,hindex]

/-- MacHale's odd-order class spectrum, from Sun 3.4(i), in the stronger
prime-kernel/cyclic-complement form. The group is constructed, not assumed. -/
theorem sun_implies_machale_affine (S : sunInput)
    (t : ℕ) (ht : 3 < t) (ho : t % 2 = 1) :
    ∃ (p m : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      ∃ H : Subgroup (ZMod p)ˣ, IsCyclic H ∧ 3 ≤ m ∧ Nat.card H = m ∧
        Nat.card (linearPart (H:=H)).ker = p ∧ IsCyclic (linearPart (H:=H)).ker ∧
        Nat.card (Aff H) = p*m ∧ Odd (Nat.card (Aff H)) ∧
        (∃ x y : Aff H, x*y ≠ y*x) ∧ Nat.card (ConjClasses (Aff H)) = t := by
  obtain ⟨p,m,k,hp,hpo,hm,hmo,hpk,hs⟩ := sun_parameters S (t/2) (by omega)
  have hp' := prime_iff_natPrime.mp hp
  letI : Fact p.Prime := ⟨hp'⟩
  obtain ⟨H,hcy,hH,hG,hN,hc⟩ := affine_of_parameters p m k hp' hm hpk
  letI : NeZero p := ⟨hp'.ne_zero⟩
  have hk : Nat.card (linearPart (H:=H)).ker = p := by
    rw [Nat.card_congr (translations (H:=H)), Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨p,m,hp',H,hcy,hm,hH,hk,isCyclic_of_prime_card hk,hG,?_,hN,by rw [hc]; omega⟩
  rw [hG]
  exact ((Nat.odd_iff).2 hpo).mul ((Nat.odd_iff).2 hmo)

theorem sun_implies_machale (S : SunConjecture) (t : ℕ) (ht : 3 < t) (ho : Odd t) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Odd (Nat.card G) ∧
      (∃ x y : G, x*y ≠ y*x) ∧ Nat.card (ConjClasses G) = t := by
  obtain ⟨p,m,hp,H,_,_,_,_,_,_,hodd,hn,hc⟩ :=
    sun_implies_machale_affine (sunConjecture_iff.mp S) t ht (Nat.odd_iff.mp ho)
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨Aff H,inferInstance,inferInstance,hodd,hn,hc⟩

end OSP.SunMacHale
#print axioms OSP.SunMacHale.affine_of_parameters
#print axioms OSP.SunMacHale.sun_implies_machale_affine
#print axioms OSP.SunMacHale.sun_implies_machale
