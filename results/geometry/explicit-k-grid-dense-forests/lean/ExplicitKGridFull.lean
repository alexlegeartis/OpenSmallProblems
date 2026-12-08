import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import SquareGridRealDirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace OSP.ExplicitGrid
open QuadraticAlgebra

def qaEval {R S : Type} [CommRing R] [CommRing S] {a : R}
    (f : R →+* S) (u : S) (hu : u*u = f a) : QuadraticAlgebra R a 0 →+* S where
  toFun z := f z.re + f z.im*u
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [re_mul,im_mul,zero_mul,add_zero,map_mul,map_add]
    calc
      _ = f x.re*f y.re + f x.im*f y.im*(u*u) +
        (f x.re*f y.im + f x.im*f y.re)*u := by rw [hu]; ring
      _ = _ := by ring

@[simp] lemma qaEval_apply {R S : Type} [CommRing R] [CommRing S] {a : R}
    (f : R →+* S) (u : S) (hu) (z : QuadraticAlgebra R a 0) :
    qaEval f u hu z = f z.re + f z.im*u := rfl

@[simp] lemma qaEval_C {R S : Type} [CommRing R] [CommRing S] {a : R}
    (f : R →+* S) (u : S) (hu : u*u = f a) (z : R) :
    qaEval f u hu (QuadraticAlgebra.C z) = f z := by simp [QuadraticAlgebra.C]

@[simp] lemma qaEval_omega {R S : Type} [CommRing R] [CommRing S] {a : R}
    (f : R →+* S) (u : S) (hu : u*u = f a) :
    qaEval f u hu (ω : QuadraticAlgebra R a 0) = u := by simp

abbrev Gauss := QuadraticAlgebra ℤ (-1) 0
abbrev Biq (D : ℤ) := QuadraticAlgebra Gauss (D : Gauss) 0

def gaussComplex : Gauss →+* ℂ :=
  qaEval (Int.castRingHom ℂ) Complex.I (by simp [Complex.I_mul_I])

noncomputable def biqComplex (D : ℤ) (hD : 0 ≤ D) (flip : Bool) : Biq D →+* ℂ :=
  qaEval gaussComplex (if flip then -(Real.sqrt D : ℂ) else (Real.sqrt D : ℂ)) (by
    have he : (Real.sqrt (D : ℝ))*(Real.sqrt (D : ℝ)) = (D : ℝ) := Real.mul_self_sqrt (by exact_mod_cast hD)
    cases flip <;> simp [← Complex.ofReal_mul,he])

def intPart (D : ℤ) (z : Biq D) : ℤ :=
  let a := z.re.re
  let b := z.re.im
  let c := z.im.re
  let d := z.im.im
  (a*a-b*b-D*(c*c-d*d))^2+(2*a*b-2*D*c*d)^2

lemma complex_norm_integer (D : ℤ) (hD : 0 ≤ D) (z : Biq D) :
    (biqComplex D hD false z * biqComplex D hD true z) *
      star (biqComplex D hD false z * biqComplex D hD true z) =
    (intPart D z : ℂ) := by
  have hs : ((Real.sqrt (D : ℝ) : ℝ) : ℂ)^2=(D:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by exact_mod_cast hD),Complex.ofReal_intCast]
  have hi : Complex.I^2 = -1 := Complex.I_sq
  simp only [biqComplex,gaussComplex,qaEval_apply,Bool.false_eq_true,if_false,if_true,
    Int.coe_castRingHom,star_mul,star_add,star_neg,star_intCast,Complex.star_def,
    Complex.conj_I,Complex.conj_ofReal,intPart,Int.cast_add,Int.cast_sub,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  calc
    _ = (((z.re.re : ℂ)+(z.re.im : ℂ)*Complex.I)^2 -
        ((z.im.re : ℂ)+(z.im.im : ℂ)*Complex.I)^2*((Real.sqrt (D : ℝ) : ℝ) : ℂ)^2) *
        (((z.re.re : ℂ)-(z.re.im : ℂ)*Complex.I)^2 -
        ((z.im.re : ℂ)-(z.im.im : ℂ)*Complex.I)^2*((Real.sqrt (D : ℝ) : ℝ) : ℂ)^2) := by ring
    _ = _ := by
      rw [hs]
      set a : ℂ := (z.re.re : ℂ)
      set b : ℂ := (z.re.im : ℂ)
      set c : ℂ := (z.im.re : ℂ)
      set d : ℂ := (z.im.im : ℂ)
      have h1 : (a+b*Complex.I)^2-(c+d*Complex.I)^2*(D:ℂ) =
        (a*a-b*b-(D:ℂ)*(c*c-d*d))+(2*a*b-2*(D:ℂ)*c*d)*Complex.I := by
          linear_combination (b^2-(D:ℂ)*d^2)*hi
      have h2 : (a-b*Complex.I)^2-(c-d*Complex.I)^2*(D:ℂ) =
        (a*a-b*b-(D:ℂ)*(c*c-d*d))-(2*a*b-2*(D:ℂ)*c*d)*Complex.I := by
          linear_combination (b^2-(D:ℂ)*d^2)*hi
      rw [h1,h2]
      linear_combination -(2*a*b-2*(D:ℂ)*c*d)^2*hi


lemma affine_irrational_zero {u : ℝ} (hu : Irrational u) {a b : ℤ}
    (h : (a : ℝ)+(b : ℝ)*u=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · rw [hb,Int.cast_zero,zero_mul,add_zero] at h
    exact ⟨by exact_mod_cast h,hb⟩
  · have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    exact False.elim (hu.ne_rational (-a) b ((eq_div_iff hbr).mpr (by rw [Int.cast_neg]; linarith)))

lemma biq_complex_injective (D : ℤ) (hD : 0 ≤ D) (hn : ¬ IsSquare D) (flip : Bool) :
    Function.Injective (biqComplex D hD flip) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let u := if flip then -Real.sqrt (D : ℝ) else Real.sqrt (D : ℝ)
  have irr : Irrational u := by
    have h := (irrational_sqrt_intCast_iff_of_nonneg hD).mpr hn
    cases flip
    · exact h
    · exact h.neg
  have hdef : biqComplex D hD flip z =
      ((z.re.re : ℂ)+(z.re.im : ℂ)*Complex.I)+((z.im.re : ℂ)+(z.im.im : ℂ)*Complex.I)*(u:ℂ) := by
    cases flip <;> simp [biqComplex,gaussComplex,u]
  rw [hdef] at hz
  have ha : (z.re.re : ℝ)+(z.im.re : ℝ)*u=0 := by
    simpa [Complex.add_re,Complex.mul_re,Complex.mul_im] using congrArg Complex.re hz
  have hb : (z.re.im : ℝ)+(z.im.im : ℝ)*u=0 := by
    simpa [Complex.add_im,Complex.mul_re,Complex.mul_im] using congrArg Complex.im hz
  obtain ⟨h₁,h₂⟩ := affine_irrational_zero irr ha
  obtain ⟨h₃,h₄⟩ := affine_irrational_zero irr hb
  ext <;> simp [h₁,h₂,h₃,h₄]

theorem biq_norm_ge_one (D : ℤ) (hD : 0 ≤ D) (hn : ¬ IsSquare D)
    {z : Biq D} (hz : z ≠ 0) :
    1 ≤ ‖biqComplex D hD false z * biqComplex D hD true z‖ := by
  let w := biqComplex D hD false z * biqComplex D hD true z
  have hw : w ≠ 0 := mul_ne_zero
    (fun h => hz (biq_complex_injective D hD hn false (by simpa using h)))
    (fun h => hz (biq_complex_injective D hD hn true (by simpa using h)))
  have hi := complex_norm_integer D hD z
  change w * star w = (intPart D z : ℂ) at hi
  rw [Complex.star_def,Complex.mul_conj'] at hi
  have hsq : ‖w‖^2 = (intPart D z : ℝ) := by
    exact_mod_cast hi
  have hpos : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
  have hp : (0 : ℤ) < intPart D z := by
    exact_mod_cast (show (0 : ℝ) < intPart D z by rw [← hsq]; positivity)
  have hb : (1 : ℝ) ≤ intPart D z := by exact_mod_cast (show (1:ℤ) ≤ intPart D z by omega)
  change 1 ≤ ‖w‖
  nlinarith

abbrev Res (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

lemma residue_square (p : ℕ) : (ω : Res p)*(ω : Res p) = -1 := by
  ext <;> simp

def gaussResidue (p : ℕ) : Gauss →+* Res p :=
  qaEval (Int.castRingHom (Res p)) ω (by simpa using residue_square p)

def biqResidue (p : ℕ) [NeZero p] (D : ℤ) (hd : (D : ZMod p) = -1) : Biq D →+* Res p :=
  qaEval (gaussResidue p) ω (by
    rw [residue_square,map_intCast]
    ext <;> simp [hd])

def genS (D : ℤ) : Biq D := ω
def genI (D : ℤ) : Biq D := QuadraticAlgebra.C (ω : Gauss)
def gaussSlot (D : ℤ) (x y : ℤ) : Biq D := QuadraticAlgebra.C (⟨x,y⟩ : Gauss)

def wp (D j : ℤ) : Biq D := (j+1 : ℤ)+(1-j : ℤ)*genS D*genI D
def wm (D j : ℤ) : Biq D := (j+1 : ℤ)-(1-j : ℤ)*genS D*genI D

lemma residue_pair (p : ℕ) [NeZero p] (D j : ℤ) (hd : (D : ZMod p) = -1) :
    biqResidue p D hd (wp D j) = (2*j : ℤ) ∧
      biqResidue p D hd (wm D j) = (2 : Res p) := by
  have hs : biqResidue p D hd (genS D) = ω := by simp [genS,biqResidue]
  have hi : biqResidue p D hd (genI D) = ω := by simp [genI,biqResidue,gaussResidue]
  constructor
  · simp only [wp,map_add,map_mul,map_intCast,hs,hi]
    rw [mul_assoc,residue_square]
    push_cast
    ring
  · simp only [wm,map_sub,map_mul,map_intCast,hs,hi]
    rw [mul_assoc,residue_square]
    push_cast
    ring

lemma residue_gauss (p : ℕ) [NeZero p] (D x y : ℤ) (hd : (D : ZMod p) = -1) :
    biqResidue p D hd (gaussSlot D x y) = (⟨(x : ZMod p),(y : ZMod p)⟩ : Res p) := by
  ext <;> simp [gaussSlot,biqResidue,gaussResidue]

#print axioms biq_norm_ge_one

open Finset Matrix Polynomial

noncomputable def rowPoly {F : Type} [CommSemiring F] {k : ℕ} (v : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, monomial j.val (v j)

lemma rowPoly_eval {F : Type} [CommSemiring F] {k : ℕ} (v : Fin k → F) (x : F) :
    (rowPoly v).eval x = ∑ j : Fin k, v j*x^j.val := by simp [rowPoly,eval_finsetSum,eval_monomial]

lemma rowPoly_coeff {F : Type} [CommSemiring F] {k : ℕ} (v : Fin k → F) (i : Fin k) :
    (rowPoly v).coeff i.val = v i := by
  classical
  rw [rowPoly,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [coeff_monomial,show j.val ≠ i.val from fun e => h (Fin.ext e)]
  · simp

lemma rowPoly_deg {F : Type} [CommSemiring F] {k : ℕ} (v : Fin k → F) :
    (rowPoly v).natDegree ≤ k-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (by have := j.isLt; omega)

lemma map_degree_star {F : Type} [Field F] [StarRing F] (P : Polynomial F) :
    (P.map (starRingEnd F)).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (starRingAut (R := F)).injective P

theorem residue_matrix_nonsingular {F : Type} [Field F] [StarRing F] {a b : ℕ}
    (h₁ : a ≤ b) (h₂ : b ≤ a+1) (ha : 0 < a)
    (f X Y u : (Fin a ⊕ Fin b) → F)
    (hf : ∀ j, f j ≠ 0) (hy : ∀ j, Y j ≠ 0) (hu : Function.Injective u)
    (hsu : ∀ j, star (u j) = u j)
    (hN : ∀ j, X j * star (X j) = u j * (Y j * star (Y j))) :
    (Matrix.of fun i j => Sum.elim
      (fun z : Fin a => f i*X i*u i^z.val) (fun z : Fin b => f i*Y i*u i^z.val) j).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v,hv,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let A := rowPoly (fun j => v (Sum.inr j))
  let B := rowPoly (fun j => v (Sum.inl j))
  have hn : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! hz
    apply hv
    funext j
    cases j with
    | inl j => have he := congrArg (fun (p : Polynomial F) => p.coeff j.val) hz.2
               simpa [B,rowPoly_coeff] using he
    | inr j => have he := congrArg (fun (p : Polynomial F) => p.coeff j.val) hz.1
               simpa [A,rowPoly_coeff] using he
  let Ap := A * A.map (starRingEnd F)
  let Bp := B * B.map (starRingEnd F)
  let D := Ap - Polynomial.X * Bp
  have hzA : Ap = 0 ↔ A = 0 := by
    dsimp [Ap]
    rw [mul_eq_zero,Polynomial.map_eq_zero_iff (starRingAut (R := F)).injective,or_self]
  have hzB : Bp = 0 ↔ B = 0 := by
    dsimp [Bp]
    rw [mul_eq_zero,Polynomial.map_eq_zero_iff (starRingAut (R := F)).injective,or_self]
  have degA : A ≠ 0 → Ap.natDegree = 2*A.natDegree := by
    intro hh
    dsimp [Ap]
    rw [natDegree_mul hh (fun h => hh ((Polynomial.map_eq_zero_iff (starRingAut (R := F)).injective).mp h)),
        map_degree_star]
    omega
  have degB : B ≠ 0 → Bp.natDegree = 2*B.natDegree := by
    intro hh
    dsimp [Bp]
    rw [natDegree_mul hh (fun h => hh ((Polynomial.map_eq_zero_iff (starRingAut (R := F)).injective).mp h)),
        map_degree_star]
    omega
  have hD : D ≠ 0 := by
    intro h
    have he : Ap = Polynomial.X * Bp := sub_eq_zero.mp h
    have hAp : A ≠ 0 := by
      intro ha
      have hb : Bp = 0 := (mul_eq_zero.mp (he.symm.trans (hzA.mpr ha))).resolve_left X_ne_zero
      exact hn.elim (fun t => t ha) (fun t => t (hzB.mp hb))
    have hBp : B ≠ 0 := by
      intro hb
      have h' : Ap = 0 := by rw [he,hzB.mpr hb,mul_zero]
      exact hAp (hzA.mp h')
    have hp := congrArg Polynomial.natDegree he
    rw [degA hAp,natDegree_mul X_ne_zero (fun hz => hBp (hzB.mp hz)),natDegree_X,degB hBp] at hp
    omega
  have hDeg : D.natDegree < a+b := by
    have ha' : A.natDegree ≤ b-1 := rowPoly_deg _
    have hb' : B.natDegree ≤ a-1 := rowPoly_deg _
    have hda : Ap.natDegree ≤ 2*(b-1) := by
      by_cases h : A=0
      · rw [hzA.mpr h,natDegree_zero]; omega
      · rw [degA h]; omega
    have hdb : (Polynomial.X * Bp).natDegree ≤ 2*(a-1)+1 := by
      by_cases h : B=0
      · rw [hzB.mpr h,mul_zero,natDegree_zero]; omega
      · rw [natDegree_mul X_ne_zero (fun hz => h (hzB.mp hz)),natDegree_X,degB h]; omega
    have hg := natDegree_sub_le Ap (Polynomial.X*Bp)
    change (Ap - Polynomial.X * Bp).natDegree < _
    exact hg.trans_lt (max_lt (by omega) (by omega))
  have hRoots : ∀ i, D.eval (u i) = 0 := by
    intro i
    have e := congrFun hzero i
    simp only [Matrix.mulVec,Matrix.of_apply,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply] at e
    have er : f i * (X i * (B.eval (u i)) + Y i * (A.eval (u i))) = 0 := by
      dsimp [A,B]
      rw [rowPoly_eval,rowPoly_eval,mul_add,mul_sum,mul_sum,mul_sum,mul_sum]
      convert e using 1 <;> apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro j _ <;> ring
    have er' := (mul_eq_zero.mp er).resolve_left (hf i)
    have hrow : Y i * A.eval (u i) = -(X i * B.eval (u i)) := by
      rw [eq_neg_iff_add_eq_zero,add_comm]; exact er'
    have hstar := congrArg (starRingEnd F) hrow
    simp only [map_mul,map_neg,starRingEnd_apply] at hstar
    have heval (P : Polynomial F) : (P.map (starRingEnd F)).eval (u i) = star (P.eval (u i)) := by
      have eh : starRingEnd F (u i) = u i := hsu i
      calc
        _ = P.eval₂ (starRingEnd F) ((starRingEnd F) (u i)) := by rw [eh,eval_map]
        _ = _ := eval₂_hom (starRingEnd F) (u i)
    dsimp [D,Ap,Bp]
    simp only [eval_sub,eval_mul,eval_X,heval]
    have hh := congrArg₂ (·*·) hrow hstar
    have hh' : (Y i*star (Y i)) * (A.eval (u i)*star (A.eval (u i))) =
        (Y i*star (Y i))*(u i*(B.eval (u i)*star (B.eval (u i)))) := by
      calc
        _ = (Y i*A.eval (u i))*(star (Y i)*star (A.eval (u i))) := by ring
        _ = _ := by rw [hh]; calc
          _ = (X i * star (X i))*(B.eval (u i)*star (B.eval (u i))) := by ring
          _ = _ := by rw [hN]; ring
    exact sub_eq_zero.mpr (mul_left_cancel₀ (mul_ne_zero (hy i) (star_ne_zero.mpr (hy i))) hh')
  have hsub : Finset.univ.image u ⊆ D.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hD).mpr (hRoots i))
  have hc := (Finset.card_le_card hsub).trans (D.roots.toFinset_card_le.trans (card_roots' D))
  rw [Finset.card_image_of_injective _ hu,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hc
  omega

#print axioms residue_matrix_nonsingular


def indexNat {a b : ℕ} (i : Fin a ⊕ Fin b) : ℕ := (finSumFinEquiv i).val + 1

lemma index_le {a b : ℕ} (i : Fin a ⊕ Fin b) : indexNat i ≤ a+b := (finSumFinEquiv i).isLt

lemma index_pos {a b : ℕ} (i : Fin a ⊕ Fin b) : 0 < indexNat i := Nat.zero_lt_succ _

lemma index_inj {a b : ℕ} : Function.Injective (@indexNat a b) := by
  intro x y h
  exact finSumFinEquiv.injective (Fin.ext (Nat.succ.inj h))

def matrixBiq {a b : ℕ} (D : ℤ) (m n : (Fin a ⊕ Fin b) → ℤ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) (Biq D) :=
  Matrix.of fun i j =>
    let w := wp D (indexNat i)
    let v := wm D (indexNat i)
    let x := w * gaussSlot D (m i) (n i)
    let y := v * gaussSlot D (m i) (-n i)
    Sum.elim (fun z : Fin a => v^(2*(b-1-z.val))*w^(2*z.val)*x)
             (fun z : Fin b => v^(2*(b-1-z.val))*w^(2*z.val)*y) j

lemma factResidue (p : ℕ) [Fact p.Prime] (hp : p%4=3) :
    Fact (∀ r : ZMod p, r^2 ≠ (-1 : ZMod p)+0*r) :=
  ⟨fun r hr => (ZMod.mod_four_ne_three_of_sq_eq_neg_one (by simpa using hr : r^2 = -1)) hp⟩

lemma factor_power {F : Type} [Field F] (w v : F) (hv : v ≠ 0) {r j : ℕ} (hj : j ≤ r) :
    v^(2*(r-j))*w^(2*j) = v^(2*r)*((w/v)^2)^j := by
  rw [← pow_mul,div_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hv)).mpr
  calc
    v ^ (2*(r-j)) * w ^ (2*j) * v ^ (2*j) =
        (v ^ (2*(r-j))*v^(2*j))*w^(2*j) := by ring
    _ = _ := by rw [← pow_add,show 2*(r-j)+2*j=2*r by omega]

lemma gauss_mod_nonzero (p : ℕ) [Fact p.Prime] (m n : ℤ)
    (h : ∃ x y : ℤ, m*x+n*y=1) :
    (⟨(m : ZMod p),(n : ZMod p)⟩ : Res p) ≠ 0 := by
  intro he
  have hm : (m : ZMod p)=0 := congrArg QuadraticAlgebra.re he
  have hn : (n : ZMod p)=0 := congrArg QuadraticAlgebra.im he
  obtain ⟨x,y,hh⟩ := h
  have h1 := congrArg (fun a : ℤ => (a : ZMod p)) hh
  push_cast at h1
  simp [hm,hn] at h1

lemma residue_scalar_star (p : ℕ) (x : ZMod p) :
    star (QuadraticAlgebra.C x : Res p) = QuadraticAlgebra.C x := by
  ext <;> simp [QuadraticAlgebra.C]

lemma residues_square_injective {a b p : ℕ} [Fact p.Prime] (hbig : 2*(a+b)<p) :
    Function.Injective (fun j : Fin a ⊕ Fin b => ((indexNat j : ZMod p)^2)) := by
  intro x y h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · apply index_inj
    have hh := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt ((index_le x).trans_lt (by omega)),
      ZMod.val_natCast_of_lt ((index_le y).trans_lt (by omega))] at hh
  · have hh : ((indexNat x + indexNat y : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [he,neg_add_cancel]
    have hh' := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by have := index_le x; have := index_le y; omega),ZMod.val_zero] at hh'
    have := index_pos x
    omega

theorem concrete_modular_nonzero {a b p : ℕ} [Fact p.Prime]
    (hp : p%4=3) (hbig : 2*(a+b)<p) (ab : a ≤ b) (ba : b ≤ a+1) (ha : 0 < a)
    (D : ℤ) (hd : (D : ZMod p) = -1)
    (m n : (Fin a ⊕ Fin b) → ℤ) (prim : ∀ i, ∃ x y : ℤ, m i*x+n i*y=1) :
    (matrixBiq D m n).det ≠ 0 := by
  classical
  let := factResidue p hp
  let f : Fin a ⊕ Fin b → Res p := fun _ => 2^(2*(b-1))
  let u : Fin a ⊕ Fin b → Res p :=
    fun i => QuadraticAlgebra.C ((indexNat i : ZMod p)^2)
  let X : Fin a ⊕ Fin b → Res p :=
    fun i => (2*indexNat i : ℤ)*(⟨(m i : ZMod p),(n i : ZMod p)⟩ : Res p)
  let Y : Fin a ⊕ Fin b → Res p :=
    fun i => 2*(⟨(m i : ZMod p),(-n i : ZMod p)⟩ : Res p)
  have two0 : (2 : Res p) ≠ 0 := by
    intro he
    have he' : (2 : ZMod p) = 0 := congrArg QuadraticAlgebra.re he
    have hval := congrArg ZMod.val he'
    rw [ZMod.val_zero] at hval
    have p2 : 2 < p := by omega
    rw [show (2 : ZMod p) = (2 : ℕ) by norm_num,ZMod.val_natCast_of_lt p2] at hval
    omega
  have hu : Function.Injective u := by
    intro x y he
    exact residues_square_injective hbig (congrArg QuadraticAlgebra.re he)
  have hY : ∀ i, Y i ≠ 0 := by
    intro i
    apply mul_ne_zero two0
    simpa only [Int.cast_neg] using gauss_mod_nonzero p (m i) (-n i) (by
      obtain ⟨x,y,he⟩ := prim i
      exact ⟨x,-y,by simpa using he⟩)
  have hprod : ∀ i, X i * star (X i) = u i * (Y i * star (Y i)) := by
    intro i
    ext <;> simp [X,Y,u,QuadraticAlgebra.C,pow_two, Int.cast_natCast] <;> ring
  have hdet := residue_matrix_nonsingular ab ba ha f X Y u
    (fun _ => pow_ne_zero _ two0) hY hu (fun _ => residue_scalar_star _ _) hprod
  intro hz
  apply hdet
  have hm : (matrixBiq D m n).map (biqResidue p D hd) =
      Matrix.of fun i j => Sum.elim
      (fun z : Fin a => f i*X i*u i^z.val) (fun z : Fin b => f i*Y i*u i^z.val) j := by
    apply Matrix.ext
    intro i j
    have he := residue_pair p D (indexNat i) hd
    have ht : ((2*indexNat i : ℤ) : Res p)/(2 : Res p) = QuadraticAlgebra.C (indexNat i : ZMod p) := by
      apply (div_eq_iff two0).mpr
      push_cast
      ext <;> simp [QuadraticAlgebra.C] <;> ring
    have hs : (((2*indexNat i : ℤ) : Res p) / 2)^2 = u i := by
      rw [ht]
      ext <;> simp [QuadraticAlgebra.C,u,pow_two]
    have hcalc (q : ℕ) (hq : q ≤ b-1) (z : Res p) :
        (2 : Res p)^(2*(b-1-q))*((2*indexNat i : ℤ) : Res p)^(2*q)*z =
          f i*z*u i^q := by
      rw [factor_power _ _ two0 hq,hs]
      dsimp [f]
      ring
    rcases j with j|j
    · simp only [matrixBiq,Matrix.map_apply,Matrix.of_apply,Sum.elim_inl,map_mul,map_pow,he.1,he.2,residue_gauss]
      exact hcalc j.val (by have := j.isLt; omega) (X i)
    · simp only [matrixBiq,Matrix.map_apply,Matrix.of_apply,Sum.elim_inr,map_mul,map_pow,he.1,he.2,residue_gauss]
      simpa only [Y,Int.cast_neg] using hcalc j.val (by have := j.isLt; omega) (Y i)
  rw [← hm]
  change ((biqResidue p D hd).mapMatrix (matrixBiq D m n)).det = 0
  rw [← RingHom.map_det, hz, map_zero]

#print axioms concrete_modular_nonzero

open Matrix Finset
abbrev Idx (a b : ℕ) := Fin a ⊕ Fin b
abbrev Sq (a b : ℕ) := Matrix (Idx a b) (Idx a b) ℂ

noncomputable def rows {a b : ℕ} (f X Y u : Idx a b → ℂ) : Sq a b :=
  fun i j => Sum.elim (fun z : Fin a => f i*X i*u i^z.val) (fun z : Fin b => f i*Y i*u i^z.val) j

noncomputable def shear {a b : ℕ} (δ : ℕ) (c : ℂ) : Sq a b :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i j => if i.val = j.val+δ then -c else 0) 1

lemma det_shear {a b : ℕ} (δ : ℕ) (c : ℂ) :
    (shear (a:=a) (b:=b) δ c).det = 1 := by
  unfold shear
  rw [Matrix.det_fromBlocks_zero₁₂]
  simp

lemma shear_left {a b : ℕ} (M : Sq a b)
    (δ : ℕ) (c : ℂ) (i : Idx a b) (j : Fin a) :
    ((M * (shear (a:=a) (b:=b) δ c)) : Sq a b) i (.inl j) =
      M i (.inl j) - if h : j.val+δ < b then M i (.inr ⟨j.val+δ,h⟩)*c else 0 := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  have h1 : (∑ x : Fin a, M i (.inl x) * (shear (a:=a) (b:=b) δ c) (.inl x) (.inl j)) = M i (.inl j) := by
    simp [shear,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,mul_ite]
  rw [h1]
  by_cases h : j.val+δ < b
  · let k : Fin b := ⟨j.val+δ,h⟩
    have hh : (∑ x : Fin b, M i (.inr x) * (shear (a:=a) (b:=b) δ c) (.inr x) (.inl j)) =
        -(M i (.inr k)*c) := by
      rw [Finset.sum_eq_single k]
      · simp [shear,k,Matrix.fromBlocks_apply₂₁]
      · intro x _ hn
        have hf : x.val ≠ j.val+δ := fun he => hn (Fin.ext he)
        simp [shear,hf,Matrix.fromBlocks_apply₂₁]
      · simp
    rw [hh,dif_pos h,sub_eq_add_neg]
  · have hh : (∑ x : Fin b, M i (.inr x) * (shear (a:=a) (b:=b) δ c) (.inr x) (.inl j)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hf : x.val ≠ j.val+δ := fun he => h (he ▸ x.isLt)
      simp [shear,hf,Matrix.fromBlocks_apply₂₁]
    rw [hh,dif_neg h,sub_zero,add_zero]

lemma shear_right {a b : ℕ} (M : Sq a b)
    (δ : ℕ) (c : ℂ) (i : Idx a b) (j : Fin b) :
    ((M * (shear (a:=a) (b:=b) δ c)) : Sq a b) i (.inr j) = M i (.inr j) := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [shear,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,mul_ite]

lemma matrix_det_column_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (B : ι → ℝ) (h : ∀ i j, ‖M i j‖ ≤ B j) :
    ‖M.det‖ ≤ (Nat.factorial (Fintype.card ι) : ℝ) * ∏ j, B j := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ j, M (σ j) j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ j, B j := by
      apply sum_le_sum
      intro σ _
      rw [norm_mul,Complex.norm_intCast,← Int.cast_abs,Int.abs_eq_natAbs,Int.units_natAbs]
      simp only [Int.cast_natCast,Nat.cast_one,Int.cast_one,one_mul]
      exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h _ j))
    _ = _ := by simp [Fintype.card_perm]

lemma rows_bound {a b : ℕ} {δ : ℕ} {c : ℂ}
    (f X Y u : Idx a b → ℂ) {M Q E : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i, ‖f i‖ ≤ M) (hu : ∀ i, ‖u i‖ = 1)
    (hx : ∀ i, ‖X i‖ ≤ Q) (hy : ∀ i, ‖Y i‖ ≤ Q)
    (hsmall : ∀ i, ‖X i-c*Y i*u i^δ‖ ≤ E) :
    ‖(rows f X Y u).det‖ ≤
      (Nat.factorial (a+b) : ℝ) *
        (∏ j : Fin a, if j.val+δ < b then M*E else M*Q) *
        (M*Q)^b := by
  classical
  let A := rows f X Y u
  let C := shear (a:=a) (b:=b) δ c
  let B : Idx a b → ℝ := Sum.elim
    (fun j => if (j : Nat)+δ < b then M*E else M*Q) (fun _ => M*Q)
  have hh : ∀ i j, ‖((A*C) : Sq a b) i j‖ ≤ B j := by
    intro i j
    rcases j with j|j
    · rw [shear_left]
      change ‖f i*X i*u i^j.val - (if h : j.val+δ < b then f i*Y i*u i^(j.val+δ)*c else 0)‖ ≤
        if j.val+δ < b then M*E else M*Q
      by_cases h : j.val+δ < b
      · rw [dif_pos h,if_pos h,pow_add]
        have he : f i * X i * u i ^ j.val - f i * Y i * (u i ^ j.val * u i ^ δ) * c =
            f i * (X i-c*Y i*u i^δ) * u i^j.val := by ring
        rw [he,norm_mul,norm_mul,norm_pow,hu,one_pow,mul_one]
        exact mul_le_mul (hf i) (hsmall i) (norm_nonneg _) hM
      · rw [dif_neg h,if_neg h,sub_zero,norm_mul,norm_mul,norm_pow,hu,one_pow,mul_one]
        exact mul_le_mul (hf i) (hx i) (norm_nonneg _) hM
    · rw [shear_right]
      change ‖f i*Y i*u i^j.val‖ ≤ M*Q
      rw [norm_mul,norm_mul,norm_pow,hu,one_pow,mul_one]
      exact mul_le_mul (hf i) (hy i) (norm_nonneg _) hM
  have result := matrix_det_column_bound ((A*C) : Sq a b) B hh
  dsimp [C] at result
  rw [Matrix.det_mul,det_shear,mul_one,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
       Fintype.prod_sum_type] at result
  simpa only [A,B,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,mul_assoc] using result

#print axioms rows_bound


lemma product_physical {a b : ℕ} (ha : a ≤ b) (x y : ℝ) :
    (∏ j : Fin a, if j.val+0 < b then x else y) = x^a := by
  calc
    _ = ∏ _ : Fin a, x := by
      apply prod_congr rfl
      intro j _
      exact if_pos (by have := j.isLt; omega)
    _ = _ := by simp

lemma product_conjugate_eq (a : ℕ) (x y : ℝ) :
    (∏ j : Fin (a+1), if j.val+1 < a+1 then x else y) = x^a*y := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,lt_self_iff_false,if_false]
  congr 1
  calc
    _ = ∏ _ : Fin a, x := by
      apply prod_congr rfl
      intro j _
      exact if_pos (by have := j.isLt; omega)
    _ = _ := by simp

lemma product_conjugate_ne (a : ℕ) (x y : ℝ) :
    (∏ j : Fin a, if j.val+1 < a+1 then x else y) = x^a := by
  calc
    _ = ∏ _ : Fin a, x := by
      apply prod_congr rfl
      intro j _
      exact if_pos (by have := j.isLt; omega)
    _ = _ := by simp

theorem two_embeddings_bound {a b : ℕ} (ab : a ≤ b) (ba : b ≤ a+1) (a0 : 0 < a)
    (f X Y u f' X' Y' u' : Idx a b → ℂ) (c c' : ℂ) {M Q E : ℝ}
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ M) (hu : ∀ i, ‖u i‖ = 1)
    (hx : ∀ i, ‖X i‖ ≤ Q) (hy : ∀ i, ‖Y i‖ ≤ Q)
    (hsmall : ∀ i, ‖X i-c*Y i‖ ≤ E)
    (hf' : ∀ i, ‖f' i‖ ≤ M) (hu' : ∀ i, ‖u' i‖ = 1)
    (hx' : ∀ i, ‖X' i‖ ≤ Q) (hy' : ∀ i, ‖Y' i‖ ≤ Q)
    (hsmall' : ∀ i, ‖X' i-c'*Y' i*u' i‖ ≤ E) :
    ‖(rows f X Y u).det * (rows f' X' Y' u').det‖ ≤
      (Nat.factorial (a+b) : ℝ)^2 * M^(2*(a+b)) * E^(a+b-1) * Q^(a+b+1) := by
  have h₀ := rows_bound (δ:=0) (c:=c) f X Y u hM hf hu hx hy (by simpa using hsmall)
  have h₁ := rows_bound (δ:=1) (c:=c') f' X' Y' u' hM hf' hu' hx' hy' (by simpa using hsmall')
  rw [product_physical ab] at h₀
  rw [norm_mul]
  have h := mul_le_mul h₀ h₁ (norm_nonneg _) (by positivity :
      0 ≤ (Nat.factorial (a+b) : ℝ)*(M*E)^a*(M*Q)^b)
  rcases (show b = a ∨ b = a+1 by omega) with he|he
  · subst b
    cases a with
    | zero => omega
    | succ n =>
      rw [product_conjugate_eq] at h
      apply h.trans_eq
      rw [show 2*(n+1+(n+1)) = (n+1)+(n+1)+n+1+(n+1) by omega,
        show n+1+(n+1)-1=(n+1)+n by omega,
        show n+1+(n+1)+1=(n+1)+1+(n+1) by omega]
      simp only [mul_pow,pow_add,pow_one]
      ring
  · subst b
    rw [product_conjugate_ne] at h
    apply h.trans_eq
    rw [show 2*(a+(a+1)) = a+(a+1)+a+(a+1) by omega,
      show a+(a+1)-1=a+a by omega,show a+(a+1)+1=(a+1)+(a+1) by omega]
    simp only [mul_pow,pow_add,pow_one]
    ring

#print axioms two_embeddings_bound



noncomputable def weight (D j : ℤ) : ℂ := (j+1 : ℤ) + (1-j : ℤ)*(Real.sqrt (D : ℝ) : ℂ)*Complex.I

def gaussian (m n : ℤ) : ℂ := (m : ℂ)+(n : ℂ)*Complex.I

lemma eval_gaussSlot (D : ℤ) (hD : 0 ≤ D) (flip : Bool) (m n : ℤ) :
    biqComplex D hD flip (gaussSlot D m n) = gaussian m n := by
  simp [gaussSlot,biqComplex,gaussComplex,gaussian,QuadraticAlgebra.C]

lemma eval_wp (D : ℤ) (hD : 0 ≤ D) (j : ℤ) (flip : Bool) :
    biqComplex D hD flip (wp D j) = if flip then star (weight D j) else weight D j := by
  cases flip <;>
    simp [wp,genS,genI,biqComplex,gaussComplex,weight,QuadraticAlgebra.C,Complex.star_def] <;> ring

lemma eval_wm (D : ℤ) (hD : 0 ≤ D) (j : ℤ) (flip : Bool) :
    biqComplex D hD flip (wm D j) = if flip then weight D j else star (weight D j) := by
  cases flip <;>
    simp [wm,genS,genI,biqComplex,gaussComplex,weight,QuadraticAlgebra.C,Complex.star_def] <;> ring

lemma gaussian_star (m n : ℤ) : gaussian m (-n) = star (gaussian m n) := by
  simp [gaussian,Complex.star_def]

lemma weight_nonzero (D j : ℤ) (hj : 0 < j) : weight D j ≠ 0 := by
  intro hz
  have he := congrArg Complex.re hz
  simp [weight,Complex.mul_re,Complex.mul_im] at he
  exact (by omega : ¬ j+1=0) (by exact_mod_cast he)

lemma shear_geometric_error (e z : ℂ) (he : ‖e‖=1) :
    ‖z - (-e^2)*star z‖ = 2*|(z*star e).re| := by
  have hu : e*star e=1 := by
    simp [Complex.star_def,Complex.mul_conj',he]
  have hform : z - (-e^2)*star z = e*(z*star e + star (z*star e)) := by
    have heq : e*(z*star e)=z := calc
      _ = z*(e*star e) := by ring
      _ = _ := by rw [hu,mul_one]
    rw [mul_add,heq,star_mul,star_star]
    ring
  rw [hform,norm_mul,he,one_mul,Complex.star_def,Complex.add_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

lemma det_complex_image {a b : ℕ} (ab : a ≤ b) {D : ℤ} (hD : 0 ≤ D)
    (m n : Idx a b → ℤ) (flip : Bool) :
    let w := fun i : Idx a b => if flip then star (weight D (indexNat i)) else weight D (indexNat i)
    let v := fun i : Idx a b => if flip then weight D (indexNat i) else star (weight D (indexNat i))
    biqComplex D hD flip (matrixBiq D m n).det =
      (rows (fun i => v i^(2*(b-1))) (fun i => w i*gaussian (m i) (n i))
        (fun i => v i*gaussian (m i) (-n i)) (fun i => (w i/v i)^2)).det := by
  classical
  dsimp only
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  let w := if flip then star (weight D (indexNat i)) else weight D (indexNat i)
  let v := if flip then weight D (indexNat i) else star (weight D (indexNat i))
  have hi := weight_nonzero D (indexNat i) (by exact_mod_cast index_pos i)
  have hv : v ≠ 0 := by cases flip <;> simp [v,hi]
  have hcalc (q : ℕ) (hq : q ≤ b-1) (z : ℂ) :
      v^(2*(b-1-q))*w^(2*q)*z = v^(2*(b-1))*z*((w/v)^2)^q := by
    rw [factor_power _ _ hv hq]
    ring
  rcases j with j|j
  · simp only [RingHom.mapMatrix_apply, matrixBiq,Matrix.map_apply,Matrix.of_apply,Sum.elim_inl,map_mul,map_pow,eval_wp,eval_wm,eval_gaussSlot,rows]
    exact hcalc j.val (by have := j.isLt; omega) _
  · simp only [RingHom.mapMatrix_apply, matrixBiq,Matrix.map_apply,Matrix.of_apply,Sum.elim_inr,map_mul,map_pow,eval_wp,eval_wm,eval_gaussSlot,rows]
    exact hcalc j.val (by have := j.isLt; omega) _

theorem norm_product_from_normals {a b p : ℕ} [Fact p.Prime]
    (hp : p%4=3) (hbig : 2*(a+b)<p) (ab : a ≤ b) (ba : b ≤ a+1) (ha : 0 < a)
    (D : ℤ) (hD : 0 ≤ D) (hn : ¬IsSquare D) (hd : (D : ZMod p) = -1)
    (m n : Idx a b → ℤ) (prim : ∀ i, ∃ x y : ℤ, m i*x+n i*y=1)
    (e : ℂ) (he : ‖e‖=1) {M Q E : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hw : ∀ i : Idx a b, ‖weight D (indexNat i)‖^(2*(b-1)) ≤ M)
    (hz : ∀ i, ‖weight D (indexNat i) * gaussian (m i) (n i)‖ ≤ Q)
    (hdir : ∀ i, |(weight D (indexNat i)*gaussian (m i) (n i)*star e).re| ≤ E) :
    1 ≤ (Nat.factorial (a+b) : ℝ)^2 * M^(2*(a+b)) * (2*E)^(a+b-1) * Q^(a+b+1) := by
  let w : Idx a b → ℂ := fun i => weight D (indexNat i)
  let v : Idx a b → ℂ := fun i => star (w i)
  let c := -e^2
  let X : Idx a b → ℂ := fun i => w i * gaussian (m i) (n i)
  let Y : Idx a b → ℂ := fun i => v i * gaussian (m i) (-n i)
  let u : Idx a b → ℂ := fun i => (w i / v i)^2
  let X' : Idx a b → ℂ := fun i => v i * gaussian (m i) (n i)
  let Y' : Idx a b → ℂ := fun i => w i * gaussian (m i) (-n i)
  let u' : Idx a b → ℂ := fun i => (v i / w i)^2
  have hw0 : ∀ i, w i ≠ 0 := fun i => weight_nonzero D _ (by exact_mod_cast index_pos i)
  have hv0 : ∀ i, v i ≠ 0 := fun i => star_ne_zero.mpr (hw0 i)
  have hY : ∀ i, Y i=star (X i) := by
    intro i
    simp [X,Y,v,gaussian_star,star_mul,mul_comm]
  have hY' : ∀ i, Y' i=star (X' i) := by
    intro i
    simp [X',Y',v,gaussian_star,star_mul,mul_comm]
  have hXu : ∀ i, ‖X' i‖=‖X i‖ := by
    intro i
    simp [X',X,v,norm_mul]
  have hsm : ∀ i, ‖X i-c*Y i*u i^0‖ ≤ 2*E := by
    intro i
    rw [pow_zero,mul_one,hY]
    exact (shear_geometric_error e (X i) he).le.trans (mul_le_mul_of_nonneg_left (hdir i) (by norm_num))
  have hsm' : ∀ i, ‖X' i-c*Y' i*u' i‖ ≤ 2*E := by
    intro i
    have heq : X' i-c*Y' i*u' i=(v i/w i)*(X i-c*Y i*u i^0) := by
      dsimp [X',Y',u',X,Y]
      rw [pow_zero,mul_one]
      field_simp [hw0 i]
    rw [heq,norm_mul,norm_div,show ‖v i‖=‖w i‖ by simp [v],div_self (norm_ne_zero_iff.mpr (hw0 i)),one_mul]
    exact hsm i
  have hu : ∀ i, ‖u i‖=1 := by
    intro i
    simp [u,norm_div,norm_pow,v,hw0 i]
  have hu' : ∀ i, ‖u' i‖=1 := by
    intro i
    simp [u',norm_div,norm_pow,v,hw0 i]
  have hbound := two_embeddings_bound ab ba ha
    (fun i => v i^(2*(b-1))) X Y u (fun i => w i^(2*(b-1))) X' Y' u' c c hM hQ
    (by positivity : 0 ≤ 2*E)
    (fun i => by simpa [v,norm_pow] using hw i) hu hz
    (fun i => by rw [hY,_root_.norm_star]; exact hz i) (fun i => by simpa using hsm i)
    (fun i => by simpa [w,norm_pow] using hw i) hu'
    (fun i => (hXu i).le.trans (hz i))
    (fun i => by rw [hY',_root_.norm_star,hXu]; exact hz i) hsm'
  have hnon := concrete_modular_nonzero hp hbig ab ba ha D hd m n prim
  have hnorm := biq_norm_ge_one D hD hn hnon
  rw [det_complex_image ab hD m n false,det_complex_image ab hD m n true] at hnorm
  exact hnorm.trans hbound

#print axioms norm_product_from_normals



lemma three_mod_four_factor {N : ℕ} (hn : N%4=3) :
    ∃ p, p.Prime ∧ p%4=3 ∧ p ∣ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N.Prime
    · exact ⟨N,hN,hn,dvd_refl _⟩
    obtain ⟨m,hm,hm2,hmN⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hN
    obtain ⟨q,hNq⟩ := hm
    have hq2 : 2 ≤ q := by
      by_contra! hq
      interval_cases q <;> simp_all
    have hqN : q < N := by
      rw [hNq]
      nlinarith
    have hmul := Nat.mul_mod m q 4
    have hmq : (m%4)*(q%4)%4=3 := by rwa [← hmul,← hNq]
    have hmod : m%4=3 ∨ q%4=3 := by
      have h₁ := Nat.mod_lt m (by decide : 0 < 4)
      have h₂ := Nat.mod_lt q (by decide : 0 < 4)
      interval_cases m%4 <;> interval_cases q%4 <;> simp_all
    rcases hmod with h₃|h₃
    · obtain ⟨p,hp,hmod,hd⟩ := ih m hmN h₃
      exact ⟨p,hp,hmod,hd.trans ⟨q,hNq⟩⟩
    · obtain ⟨p,hp,hmod,hd⟩ := ih q hqN h₃
      exact ⟨p,hp,hmod,hd.trans ⟨m,by simpa [mul_comm] using hNq⟩⟩

theorem arbitrarily_large_prime3 (n : ℕ) : ∃ p, p.Prime ∧ p%4=3 ∧ n<p := by
  let N := 4*n.factorial-1
  have hf := Nat.factorial_pos n
  have hN : N%4=3 := by dsimp [N]; omega
  obtain ⟨p,hp,hp3,hd⟩ := three_mod_four_factor hN
  refine ⟨p,hp,hp3,?_⟩
  by_contra! h
  have hdF := Nat.dvd_factorial hp.pos h
  have hdprod : p ∣ 4*n.factorial := dvd_mul_of_dvd_right hdF _
  have hh := Nat.dvd_sub hdprod hd
  have hv : 4*n.factorial-N=1 := by dsimp [N]; omega
  rw [hv] at hh
  exact hp.ne_one (Nat.dvd_one.mp hh)

lemma D_nonsquare (p : ℕ) (hp : p%4=3) : ¬ IsSquare ((p : ℤ)-1) := by
  rintro ⟨z,hz⟩
  have hp' : ((p:ℤ)-1)%4=2 := by omega
  rw [hz,Int.mul_emod] at hp'
  have z0 := Int.emod_nonneg z (by decide : (4:ℤ)≠0)
  have z4 := Int.emod_lt_of_pos z (by decide : (0:ℤ)<4)
  interval_cases z%4 <;> simp_all

#print axioms arbitrarily_large_prime3
#print axioms D_nonsquare


open OSP.SquareGridShortNormals



def GridMiss (w shift x e : ℂ) (L eps : ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → t ≤ L → ∀ m n : ℤ,
    eps < ‖x+(t:ℂ)*e-(shift+w*gaussian m n)‖

lemma gaussian_dvd_scale (m n : ℤ) :
    ∃ a b g : ℤ, 1 ≤ g ∧ m=a*g ∧ n=b*g ∧
      ((m=0 ∧ n=0) ∨ ∃ s t : ℤ, a*s+b*t=1) := by
  by_cases h : m=0 ∧ n=0
  · exact ⟨m,n,1,by decide,by simp,by simp,Or.inl h⟩
  have hh : m ≠ 0 ∨ n ≠ 0 := by omega
  have hg : 0 < Int.gcd m n := by
    exact Nat.pos_of_ne_zero (fun hz => h (Int.gcd_eq_zero_iff.mp hz))
  let g : ℤ := Int.gcd m n
  let a := m/g
  let b := n/g
  have hg' : 1 ≤ g := by
    have hh : (0:ℤ)<g := by
      change (0:ℤ) < ((Int.gcd m n : ℕ) : ℤ)
      exact_mod_cast hg
    omega
  have ha : a*g=m := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have hb : b*g=n := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have hgg : Int.gcd a b=1 := Int.gcd_ediv_gcd_ediv_gcd (by omega : 0 < Int.gcd m n)
  have hBez := Int.gcd_eq_gcd_ab a b
  rw [hgg] at hBez
  exact ⟨a,b,g,hg',ha.symm,hb.symm,Or.inr ⟨_,_,hBez.symm⟩⟩

lemma euclideanMiss_scaled {w shift x e : ℂ} {L eps : ℝ}
    (hw : w ≠ 0) (_hu : ‖e‖=1) (heps : 0<eps) (h : GridMiss w shift x e L eps) :
    let sz := ‖w‖
    let x' := (x-shift)/w
    let e' := (sz:ℂ)*e/w
    EuclideanMiss x'.re x'.im (L/sz) e'.re e'.im (eps/sz) := by
  dsimp only
  intro t m n ht hL
  have hs : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
  have ht' := h (t*‖w‖) (mul_nonneg ht (le_of_lt hs)) ((le_div_iff₀ hs).mp hL) m n
  let z := (x-shift)/w+(t:ℂ)*((‖w‖:ℂ)*e/w)-gaussian m n
  have heq : w*z = x+((t*‖w‖:ℝ):ℂ)*e-(shift+w*gaussian m n) := by
    dsimp [z]
    push_cast
    field_simp
    <;> ring
  rw [← heq,norm_mul] at ht'
  have hlt : eps/‖w‖ < ‖z‖ := (div_lt_iff₀ hs).mpr (by simpa [mul_comm] using ht')
  have hh := mul_self_lt_mul_self (div_nonneg (le_of_lt heps) (le_of_lt hs)) hlt
  rw [← pow_two,← pow_two,Complex.sq_norm,Complex.normSq_apply] at hh
  simpa [z,gaussian,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,pow_two,mul_comm t] using hh

lemma primitive_scaled_normal (dir : ReducedDirichlet ℝ)
    {w shift x e : ℂ} {L eps : ℝ} (hw : w ≠ 0) (hu : ‖e‖=1)
    (hL : 0<L) (heps : 0<eps) (heps' : eps≤‖w‖)
    (hlong : 6*‖w‖^2 ≤ L*eps)
    (miss : GridMiss w shift x e L eps) :
    ∃ m n : ℤ, (∃ a b : ℤ, m*a+n*b=1) ∧
      ‖w*gaussian m n‖ ≤ 3*‖w‖^2/eps ∧
      |(w*gaussian m n*star e).re| ≤ 2*‖w‖^2/L := by
  let d := ‖w‖
  have hd : 0 < d := norm_pos_iff.mpr hw
  let u := (d:ℂ)*e/w
  let x' := (x-shift)/w
  let ell := L/d
  let δ := eps/d
  have hun : ‖u‖=1 := by
    simp only [u,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,hu,mul_one]
    exact div_self hd.ne'
  have hunit : u.re*u.re+u.im*u.im=1 := by
    have hq := Complex.sq_norm u
    rw [hun,one_pow,Complex.normSq_apply] at hq
    exact hq.symm
  have hδ : 0<δ := div_pos heps hd
  have hδ' : δ≤1 := (div_le_one hd).mpr heps'
  have hl : 6 ≤ ell*δ := by
    dsimp [ell,δ]
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos hd hd),← pow_two]
    exact hlong
  obtain ⟨m,n,hn⟩ := short_normal_all_directions OSP.SquareGridReal.integer_coordinates dir x'.re x'.im
    ell u.re u.im δ hunit (div_nonneg hL.le hd.le) hδ hδ' hl
    (fun a h => ⟨a⁻¹,mul_inv_cancel₀ h.ne'⟩) (euclideanMiss_scaled hw hu heps miss)
  have nonzero : ¬ (m=0 ∧ n=0) := by
    rintro ⟨rfl,rfl⟩
    have h := hn.1
    norm_num [normalSq] at h
  obtain ⟨a,b,g,hg,hm,hnb,hbad|hprim⟩ := gaussian_dvd_scale m n
  · exact (nonzero hbad).elim
  have hscale : gaussian m n = (g:ℂ)*gaussian a b := by
    simp [gaussian,hm,hnb]
    ring
  have hnrm : ‖gaussian m n‖ ≤ 3/δ := by
    have hsq := Complex.sq_norm (gaussian m n)
    rw [Complex.normSq_apply] at hsq
    have hN : ‖gaussian m n‖^2 = normalSq m n := by
      simpa [gaussian,normalSq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using hsq
    have h := hn.2.1
    rw [← hN] at h
    apply (le_div_iff₀ hδ).mpr
    by_contra! hl
    have hs := mul_self_lt_mul_self (show (0:ℝ) ≤ 3 by norm_num) hl
    nlinarith
  have hg' : (1:ℝ)≤g := by exact_mod_cast hg
  have hna : ‖gaussian a b‖ ≤ 3/δ := by
    rw [hscale,norm_mul,Complex.norm_intCast,abs_of_nonneg (by linarith : (0:ℝ)≤g)] at hnrm
    exact (by nlinarith [mul_nonneg (show (0:ℝ)≤g-1 by linarith) (norm_nonneg (gaussian a b))])
  have hdot : (gaussian m n*star u).re = (m:ℝ)*u.re+(n:ℝ)*u.im := by
    simp [gaussian,Complex.mul_re,Complex.mul_im]
  have hbigDot : |(gaussian m n*star u).re| ≤ 2/ell := by
    apply (le_div_iff₀ (div_pos hL hd)).mpr
    have h := abs_le.mpr ⟨hn.2.2.1,hn.2.2.2⟩
    rw [abs_mul,abs_of_pos (div_pos hL hd),← hdot,mul_comm] at h
    exact h
  have hsdot : (gaussian m n*star u).re=(g:ℝ)*(gaussian a b*star u).re := by
    rw [hscale,mul_assoc]
    simp [Complex.mul_re]
  have hsmallDot : |(gaussian a b*star u).re| ≤ 2/ell := by
    rw [hsdot,abs_mul,abs_of_nonneg (by linarith : (0:ℝ)≤g)] at hbigDot
    nlinarith [mul_nonneg (show (0:ℝ)≤g-1 by linarith) (abs_nonneg (gaussian a b*star u).re)]
  refine ⟨a,b,hprim,?_ ,?_⟩
  · rw [norm_mul]
    have eq : d*(3/δ)=3*d^2/eps := by dsimp [δ]; field_simp
    exact (mul_le_mul_of_nonneg_left hna hd.le).trans_eq eq
  · have hww : w*star w=(d:ℂ)^2 := by simpa [d,Complex.star_def] using Complex.mul_conj' w
    have hfactor : (d:ℂ)* (gaussian a b*star u) = w*gaussian a b*star e := by
      change (d:ℂ)*(gaussian a b*(starRingEnd ℂ) ((d:ℂ)*e/w)) = _
      rw [map_div₀,map_mul,Complex.conj_ofReal]
      change w*(starRingEnd ℂ) w=(d:ℂ)^2 at hww
      change _ = w*gaussian a b*(starRingEnd ℂ) e
      have hc : (starRingEnd ℂ) w ≠ 0 := star_ne_zero.mpr hw
      field_simp
      linear_combination -(gaussian a b*(starRingEnd ℂ) e)*hww

    rw [← hfactor]
    change |(((d:ℂ)*(gaussian a b*star u)).re)| ≤ _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_pos hd]
    have eq : d*(2/ell)=2*d^2/L := by dsimp [ell]; field_simp
    exact (mul_le_mul_of_nonneg_left hsmallDot hd.le).trans_eq eq

#print axioms primitive_scaled_normal




noncomputable def rate (k : ℕ) (eps : ℝ) : ℝ :=
  eps ^ (-(k+1 : ℝ)/(k-1 : ℝ))

lemma rate_properties {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (he : 0<eps) (he1 : eps≤1) :
    0 < rate k eps ∧ 1 ≤ rate k eps * eps ∧ (rate k eps)^(k-1)*eps^(k+1)=1 := by
  have hkn : (k : ℝ) ≥ 2 := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k:ℝ)-1 := by linarith
  have hkn' : (0 : ℝ) < ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
  refine ⟨Real.rpow_pos_of_pos he _, ?_,?_⟩
  · have h : eps ^ (-1:ℝ) ≤ rate k eps :=
      Real.rpow_le_rpow_of_exponent_ge he he1 (by
        apply (div_le_iff₀ hkpos).mpr
        linarith)
    rw [Real.rpow_neg_one] at h
    have := mul_le_mul_of_nonneg_right h he.le
    rwa [inv_mul_cancel₀ he.ne'] at this
  · unfold rate
    rw [← Real.rpow_natCast,← Real.rpow_mul he.le,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,
      div_mul_cancel₀ _ hkpos.ne']
    rw [Real.rpow_neg he.le]
    have hap : eps ^ (k+1:ℝ) = eps^(k+1) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [hap,inv_mul_cancel₀ (pow_ne_zero _ he.ne')]

lemma length_budget {k : ℕ} (hk : 2≤k) {B K eps : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (he : 0<eps) (he1 : eps≤1) :
    let C := 1+6*B+K
    let L := C*rate k eps
    0 < L ∧ 6*B ≤ L*eps ∧ K < L^(k-1)*eps^(k+1) := by
  dsimp only
  obtain ⟨hr,hr₁,hr₂⟩ := rate_properties hk he he1
  let C := 1+6*B+K
  have hc : 1 ≤ C := by dsimp [C]; linarith
  have hp : 0 < C := by linarith
  have hb : 6*B ≤ C := by dsimp [C]; linarith
  have hKc : K<C := by dsimp [C]; linarith
  change 0 < C*rate k eps ∧ 6*B≤C*rate k eps*eps ∧ K<(C*rate k eps)^(k-1)*eps^(k+1)
  refine ⟨mul_pos hp hr,hb.trans ?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hr₁ hp.le]
  · rw [mul_pow,mul_assoc,hr₂,mul_one]
    exact hKc.trans_le (by
      have h := pow_le_pow_right₀ hc (show 1≤k-1 by omega)
      simpa using h)



noncomputable def modulus (k : ℕ) : ℕ := Nat.find (arbitrarily_large_prime3 (2*k))

lemma modulus_spec (k : ℕ) :
    (modulus k).Prime ∧ modulus k % 4=3 ∧ 2*k<modulus k :=
  Nat.find_spec (arbitrarily_large_prime3 (2*k))

def aSize (k : ℕ) := k/2
def bSize (k : ℕ) := k-k/2
abbrev GridIndices (k : ℕ) := Idx (aSize k) (bSize k)

noncomputable def generator (k : ℕ) (i : GridIndices k) : ℂ :=
  weight ((modulus k : ℤ)-1) (indexNat i)

def segmentHits {k : ℕ} (s τ : GridIndices k → ℂ) (x e : ℂ) (L eps : ℝ) : Prop :=
  ∃ i t, 0≤t ∧ t≤L ∧ ∃ m n : ℤ, ‖x+(t:ℂ)*e-(τ i+s i*gaussian m n)‖ ≤ eps

noncomputable def visibility {k : ℕ} (s τ : GridIndices k → ℂ) (eps : ℝ) : ℝ :=
  sInf {L : ℝ | 0≤L ∧ ∀ (x e : ℂ), ‖e‖=1 → segmentHits s τ x e L eps}

theorem explicit_dense_forest (k : ℕ) (hk : 2≤k) (α : GridIndices k → ℝ) (αpos : ∀ i, 0<α i) :
    ∃ C eps0 : ℝ, 0<C ∧ 0<eps0 ∧ ∀ (τ : GridIndices k → ℂ) (eps : ℝ),
      0<eps → eps≤eps0 →
      (∀ x e : ℂ, ‖e‖=1 → segmentHits (fun i => (α i:ℂ)*generator k i) τ x e (C*rate k eps) eps) ∧
       visibility (fun i => (α i:ℂ)*generator k i) τ eps ≤ C*rate k eps := by
  classical
  let a := aSize k
  let b := bSize k
  have kab : a+b=k := by dsimp [a,b,aSize,bSize]; omega
  have ha : 0<a := by dsimp [a,aSize]; omega
  have hab : a≤b := by dsimp [a,b,aSize,bSize]; omega
  have hba : b≤a+1 := by dsimp [a,b,aSize,bSize]; omega
  let p := modulus k
  obtain ⟨hp,hp3,hpBig⟩ := modulus_spec k
  let : Fact p.Prime := ⟨hp⟩
  let D : ℤ := (p:ℤ)-1
  have hD : 0≤D := by
    have hp' : (0:ℤ) < (p:ℤ) := by exact_mod_cast (show 0<p from hp.pos)
    dsimp [D]; omega
  have hDn : ¬ IsSquare D := D_nonsquare p hp3
  have hDmod : (D : ZMod p)= -1 := by simp [D]
  let w := generator k
  let u : GridIndices k → ℂ := fun i => (α i:ℂ)*w i
  have hw0 : ∀ i, w i ≠ 0 := fun i => weight_nonzero D _ (by exact_mod_cast index_pos i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => mul_ne_zero (by exact_mod_cast (αpos i).ne') (hw0 i)
  have hu : ∀ i, ‖u i‖=α i*‖w i‖ := fun i => by
    simp [u,norm_mul,Real.norm_eq_abs,abs_of_pos (αpos i)]
  let eps0 : ℝ := (1+∑ i : GridIndices k, (‖u i‖)⁻¹)⁻¹
  have he0 : 0<eps0 := by dsimp [eps0]; positivity
  have eps01 : eps0≤1 := by
    dsimp [eps0]
    have h : (1:ℝ) ≤ 1+∑ i : GridIndices k, (‖u i‖)⁻¹ := by
      have h' : (0:ℝ) ≤ ∑ i : GridIndices k, (‖u i‖)⁻¹ := by positivity
      linarith
    exact inv_le_one_of_one_le₀ h
  have hepsu : ∀ i, eps0≤‖u i‖ := by
    intro i
    have hp := norm_pos_iff.mpr (hu0 i)
    dsimp [eps0]
    rw [inv_le_comm₀ (by positivity) hp]
    have hle := Finset.single_le_sum (f := fun i : GridIndices k => (‖u i‖)⁻¹)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  let f : GridIndices k → ℝ := fun i => ‖u i‖^2+α i*‖w i‖^2+‖w i‖^(2*(b-1))
  let B : ℝ := 1+∑ i, f i
  have hf : ∀ i, 0≤f i := by intro i; have h := αpos i; dsimp [f]; positivity
  have hB : 0≤B := by
    have hs : (0:ℝ) ≤ ∑ i : GridIndices k, f i := Finset.sum_nonneg (fun i _ => hf i)
    dsimp [B]; linarith
  have hbds : ∀ i, ‖u i‖^2 ≤ B ∧ α i*‖w i‖^2 ≤ B ∧ ‖w i‖^(2*(b-1)) ≤ B := by
    intro i
    have he := Finset.single_le_sum (f:=f) (fun i _ => hf i) (Finset.mem_univ i)
    dsimp [f] at he
    dsimp [B]
    have h1 : 0 ≤ ‖u i‖^2 := by positivity
    have h2 : 0 ≤ α i*‖w i‖^2 := mul_nonneg (αpos i).le (sq_nonneg _)
    have h3 : 0 ≤ ‖w i‖^(2*(b-1)) := by positivity
    exact ⟨by linarith,by linarith,by linarith⟩
  let K := (Nat.factorial k : ℝ)^2*B^(2*k)*(4*B)^(k-1)*(3*B)^(k+1)
  have hK : 0≤K := by dsimp [K]; positivity
  let C := 1+6*B+K
  have hc : 0<C := by dsimp [C]; linarith
  refine ⟨C,eps0,hc,he0,?_⟩
  intro τ eps he hes
  let L := C*rate k eps
  obtain ⟨hL,hlen,hlenK⟩ := length_budget hk hB hK he (hes.trans eps01)
  have hits : ∀ x e : ℂ, ‖e‖=1 → segmentHits u τ x e L eps := by
    intro x e he'
    by_contra! hno
    have misses : ∀ i, GridMiss (u i) (τ i) x e L eps := by
      intro i t ht htL m n
      exact lt_of_not_ge (fun h => hno ⟨i,t,ht,htL,m,n,h⟩)
    have hN (i : GridIndices k) := primitive_scaled_normal OSP.SquareGridReal.reducedDirichlet_real
      (hu0 i) he' hL he (hes.trans (hepsu i))
      (le_trans (mul_le_mul_of_nonneg_left (hbds i).1 (by norm_num)) hlen) (misses i)
    choose m n hprim hn hdir using hN
    have hN' : ∀ i, ‖w i*gaussian (m i) (n i)‖ ≤ 3*B/eps := by
      intro i
      have hmi := hn i
      have hl : ‖u i*gaussian (m i) (n i)‖ = α i*‖w i*gaussian (m i) (n i)‖ := by
        rw [show u i*gaussian (m i) (n i) = (α i:ℂ)*(w i*gaussian (m i) (n i)) by dsimp [u]; ring,
          norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (αpos i)]
      rw [hl,hu i] at hmi
      apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbds i).2.1 (by norm_num)) he.le)
      apply (le_div_iff₀ he).mpr
      apply le_of_mul_le_mul_left _ (αpos i)
      have hh := (le_div_iff₀ he).mp hmi
      nlinarith [show (α i*‖w i‖)^2=(α i)^2*‖w i‖^2 by ring]
    have hd' : ∀ i, |(w i*gaussian (m i) (n i)*star e).re| ≤ 2*B/L := by
      intro i
      have hmi := hdir i
      have hl : |(u i*gaussian (m i) (n i)*star e).re| =
          α i*|(w i*gaussian (m i) (n i)*star e).re| := by
        rw [show u i*gaussian (m i) (n i)*star e = (α i:ℂ)*(w i*gaussian (m i) (n i)*star e) by dsimp [u]; ring]
        simp [Complex.mul_re,abs_mul,abs_of_pos (αpos i)]
      rw [hl,hu i] at hmi
      apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbds i).2.1 (by norm_num)) hL.le)
      apply (le_div_iff₀ hL).mpr
      apply le_of_mul_le_mul_left _ (αpos i)
      have hh := (le_div_iff₀ hL).mp hmi
      nlinarith [show (α i*‖w i‖)^2=(α i)^2*‖w i‖^2 by ring]
    have H := norm_product_from_normals hp3 (by simpa only [kab] using hpBig) hab hba ha
      D hD hDn hDmod m n hprim e he' hB (by positivity : 0≤3*B/eps) (by positivity : 0≤2*B/L)
      (fun i => (hbds i).2.2) hN' hd'
    rw [kab, show 2*(2*B/L)=4*B/L by ring,div_pow,div_pow] at H
    have hx := (le_div_iff₀ (pow_pos he _)).mp (show
      (1:ℝ) ≤ ((Nat.factorial k : ℝ)^2*B^(2*k)*((4*B)^(k-1)/L^(k-1))*(3*B)^(k+1))/eps^(k+1) by
      simpa only [mul_div_assoc] using H)
    rw [one_mul] at hx
    have hx' : eps^(k+1) ≤ K/L^(k-1) := hx.trans_eq (by dsimp [K]; ring)
    have hh := (le_div_iff₀ (pow_pos hL _)).mp hx'
    exact (not_le_of_gt hlenK) (by simpa only [mul_comm] using hh)
  refine ⟨hits, csInf_le ?_ ⟨hL.le,hits⟩⟩
  exact ⟨0,fun x hx => hx.1⟩

#print axioms explicit_dense_forest

end OSP.ExplicitGrid
