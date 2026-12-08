import FugledeStep

namespace OSP.Fuglede
open scoped IntermediateField BigOperators

theorem remove_all_digits_in_complex {I : Type*} [Fintype I] [DecidableEq I]
    (e p a m : ℕ) (he : 0 < e) (hp : p.Prime) (ho : 2 < p) (hm : ¬p ∣ m)
    (hm0 : 0 < m) (hcop : e.Coprime p)
    (C : I → I → ℂ) (r : I → ℂ) (f : I → ℕ)
    (hc : ∀ i j, (C i j)^e = 1) (hr : ∀ i, (r i)^(p^a) = 1)
    (hf : ∀ j, f j < p^a)
    (hOld : ∀ i j, rowGram (fun i j => C i j * r i ^ f j)
       (fun i j => (C i j)⁻¹ * (r i)⁻¹ ^ f j) i j = gramDelta m i j) :
    ∀ i j, rowGram C (fun i j => (C i j)⁻¹) i j = gramDelta m i j := by
  let L := e*p^a
  have hL : 0 < L := Nat.mul_pos he (pow_pos hp.pos _)
  let u := Complex.exp (2 * Real.pi * Complex.I / e)
  let v := Complex.exp (2 * Real.pi * Complex.I / L)
  have hu : IsPrimitiveRoot u e := Complex.isPrimitiveRoot_exp _ (by omega)
  have hv : IsPrimitiveRoot v L := Complex.isPrimitiveRoot_exp _ (by omega)
  letI : NeZero e := ⟨by omega⟩
  let R := Algebra.adjoin ℤ ({v} : Set ℂ)
  let φ : R →+* ℂ := R.val.toRingHom
  have hφ : Function.Injective φ := Subtype.val_injective
  have hzC (i j : I) : (C i j)^L = 1 := by
    rw [show L = e*p^a from rfl,pow_mul,hc,one_pow]
  have hzr (i : I) : (r i)^L = 1 := by
    rw [show L = p^a*e by simp [L,mul_comm],pow_mul,hr,one_pow]
  have hzCi (i j : I) : ((C i j)⁻¹)^L = 1 := by rw [inv_pow,hzC,inv_one]
  have hzri (i : I) : ((r i)⁻¹)^L = 1 := by rw [inv_pow,hzr,inv_one]
  let Cr : I → I → R := fun i j => ⟨C i j,root_lattice _ _ _ hL hv (hzC i j)⟩
  let Ci : I → I → R := fun i j => ⟨(C i j)⁻¹,root_lattice _ _ _ hL hv (hzCi i j)⟩
  let rr : I → R := fun i => ⟨r i,root_lattice _ _ _ hL hv (hzr i)⟩
  let ri : I → R := fun i => ⟨(r i)⁻¹,root_lattice _ _ _ hL hv (hzri i)⟩
  have rnonzero i : r i ≠ 0 := by
    intro hz
    have hi := hr i
    rw [hz,zero_pow (pow_ne_zero a hp.ne_zero)] at hi
    exact zero_ne_one hi
  have hrInv i : rr i * ri i = 1 := by
    apply hφ
    change r i * (r i)⁻¹ = 1
    exact mul_inv_cancel₀ (rnonzero i)
  have hpa i : rr i^(p^a) = 1 := by
    apply hφ
    exact hr i
  have hcoeff i j k : φ (Cr i k * Ci j k) ∈ ℚ⟮u⟯ := by
    change C i k * (C j k)⁻¹ ∈ ℚ⟮u⟯
    apply mul_mem (root_subfield _ _ _ he hu (hc i k))
    exact inv_mem (root_subfield _ _ _ he hu (hc j k))
  let good (b : ℕ) : Prop := ∀ i j,
    rowGram (fourierLevel Cr rr p f b) (fourierLevel Ci ri p f b) i j = gramDelta m i j
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have ho' : good a := by
    intro i j
    apply hφ
    simpa [rowGram,gramDelta,apply_ite,fourierLevel,reducedFrequency,Cr,Ci,rr,ri,φ,
      Nat.mod_eq_of_lt (hf _)] using hOld i j
  have hdown : ∀ n, good (n+1) → good n := by
    intro n
    exact finite_digit_step φ hφ (rootCoordinate v hL hv)
      (rootCoordinate_injective v hL hv) e p a n m hp ho hm hmC hcop u hu Cr Ci rr ri f
      hrInv hpa hcoeff
  have hall (b : ℕ) : good b → good 0 := by
    induction b with
    | zero => exact id
    | succ b ih => exact fun hb => ih (hdown b hb)
  have h0 : good 0 := hall a ho'
  intro i j
  have hh := congrArg φ (h0 i j)
  simpa [rowGram,gramDelta,apply_ite,fourierLevel,reducedFrequency,Cr,Ci,rr,ri,φ,Nat.mod_one] using hh

#print axioms remove_all_digits_in_complex
end OSP.Fuglede

