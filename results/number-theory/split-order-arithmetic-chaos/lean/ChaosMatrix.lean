import ChaosPell
import ChaosContent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
namespace OSP.Chaos
noncomputable section
open scoped Matrix

abbrev IM := Matrix (Fin 2) (Fin 2) ℤ
abbrev RM := Matrix (Fin 2) (Fin 2) ℝ

def tMat (c a : ℕ) : IM :=
 ![![4*(c:ℤ)^2-2*(a:ℤ)*c-1, 4*(a:ℤ)*c-2*(a:ℤ)^2-2],
   ![2*(c:ℤ)^2, 2*(a:ℤ)*c-1]]
def castMat : IM →+* RM := (Int.castRingHom ℝ).mapMatrix

theorem tMat_det (c a : ℕ) : (tMat c a).det = 1 := by
  rw [Matrix.det_fin_two]
  change (4*(c:ℤ)^2-2*(a:ℤ)*c-1)*(2*(a:ℤ)*c-1) -
    (4*(a:ℤ)*c-2*(a:ℤ)^2-2)*(2*(c:ℤ)^2) = 1
  ring

theorem real_det (V : IM) : (castMat V).det = ((V.det : ℤ):ℝ) := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  change ((V 0 0:ℤ):ℝ)*((V 1 1:ℤ):ℝ) - ((V 0 1:ℤ):ℝ)*((V 1 0:ℤ):ℝ) = _
  push_cast
  rfl

theorem real_trace (V : IM) : (castMat V).trace = ((V.trace : ℤ):ℝ) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  change ((V 0 0:ℤ):ℝ)+((V 1 1:ℤ):ℝ) = _
  push_cast
  rfl

def eu (x : ℝ) : Fin 2 → ℝ := ![x,1]
def eigenAt (A : RM) (x lam : ℝ) : Prop := A *ᵥ eu x = lam • eu x

theorem eigenAt_iff (A : RM) (x lam : ℝ) :
    eigenAt A x lam ↔ A 0 0*x+A 0 1=lam*x ∧ A 1 0*x+A 1 1=lam := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    unfold eigenAt at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eu, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one] at h0 h1
    exact ⟨h0,h1⟩
  · intro h
    unfold eigenAt
    funext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eu] using h.1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eu] using h.2

theorem fixed_poly (D c b a : ℕ) (h : Pell D c b) (hc : 0<c) :
    (pa c:ℝ)*(rootVal D c b a)^2+(pb c a:ℝ)*rootVal D c b a+(pc c a:ℝ)=0 := by
  have hc' : (c:ℝ) ≠ 0 := by positivity
  have hd : (Real.sqrt (D:ℝ))^2 = D := Real.sq_sqrt (by positivity)
  have hx : (c:ℝ)*rootVal D c b a - ((c:ℝ)-a) = b*Real.sqrt D := by
    unfold rootVal
    field_simp
    try ring
  unfold pa pb pc
  push_cast
  calc
    _ = ((c:ℝ)*rootVal D c b a - ((c:ℝ)-a))^2 - ((c:ℝ)^2-1) := by ring
    _ = 0 := by rw [hx,mul_pow,hd]; linarith [realPell h]

theorem tMat_eigen (D c b a : ℕ) (h : Pell D c b) (hc : 0<c) :
    eigenAt (castMat (tMat c a)) (rootVal D c b a) (unit D c b^2) := by
  let x := rootVal D c b a
  have hx := fixed_poly D c b a h hc
  change (pa c:ℝ)*x^2+(pb c a:ℝ)*x+(pc c a:ℝ)=0 at hx
  unfold pa pb pc at hx
  push_cast at hx
  have hbot : 2*(c:ℝ)^2*x+(2*(a:ℝ)*c-1) = (unit D c b)^2 := by
    have hc' : (c:ℝ) ≠ 0 := by positivity
    have hd : (Real.sqrt (D:ℝ))^2 = D := Real.sq_sqrt (by positivity)
    have hm : (c:ℝ)*x = (c:ℝ)-a+b*Real.sqrt D := by
      dsimp [x,rootVal]
      field_simp
    unfold unit
    linear_combination (2*(c:ℝ))*hm + realPell h - (b:ℝ)^2*hd
  apply (eigenAt_iff ..).2
  change ((4*(c:ℤ)^2-2*(a:ℤ)*c-1 : ℤ):ℝ)*x +
    ((4*(a:ℤ)*c-2*(a:ℤ)^2-2 : ℤ):ℝ) = _ ∧
    ((2*(c:ℤ)^2 : ℤ):ℝ)*x + ((2*(a:ℤ)*c-1 : ℤ):ℝ) = _
  push_cast
  refine ⟨?_,hbot⟩
  linear_combination x*hbot-2*hx

theorem eigen_poly (V : IM) (x lam : ℝ) (h : eigenAt (castMat V) x lam) :
    (V 1 0:ℝ)*x^2+((V 1 1 - V 0 0 : ℤ):ℝ)*x+((-V 0 1 : ℤ):ℝ)=0 := by
  obtain ⟨ht,hb⟩ := (eigenAt_iff ..).1 h
  change (V 0 0:ℝ)*x+(V 0 1:ℝ)=lam*x at ht
  change (V 1 0:ℝ)*x+(V 1 1:ℝ)=lam at hb
  push_cast
  linear_combination x*hb-ht

theorem eigen_prod (A B : RM) (x a b : ℝ) (ha : eigenAt A x a) (hb : eigenAt B x b) :
    eigenAt (A*B) x (a*b) := by
  unfold eigenAt at *
  rw [← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul,mul_comm b a]

theorem eigen_pow (A : RM) (x lam : ℝ) (h : eigenAt A x lam) (k : ℕ) :
    eigenAt (A^k) x (lam^k) := by
  induction k with
  | zero => simp [eigenAt]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact eigen_prod (A^k) A x _ _ ih h

theorem eigen_val_eq {A : RM} {x v w : ℝ} (hv : eigenAt A x v) (hw : eigenAt A x w) :
    v = w := ((eigenAt_iff ..).1 hv).2.symm.trans ((eigenAt_iff ..).1 hw).2

theorem eigen_neg {A : RM} {x lam : ℝ} (h : eigenAt A x lam) :
    eigenAt (-A) x (-lam) := by
  unfold eigenAt at *
  rw [Matrix.neg_mulVec, h,neg_smul]

theorem tMat_trace (c a : ℕ) : (tMat c a).trace = 4*(c:ℤ)^2-2 := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  change (4*(c:ℤ)^2-2*(a:ℤ)*c-1)+(2*(a:ℤ)*c-1) = _
  ring

theorem trace_of_eigen (A : RM) (x lam : ℝ) (hd : A.det=1) (he : eigenAt A x lam) :
    A.trace = lam + lam⁻¹ := by
  rw [Matrix.det_fin_two] at hd
  obtain ⟨h0,h1⟩ := (eigenAt_iff ..).1 he
  have hp : lam * (A 0 0 + A 1 1 - lam) = 1 := by
    linear_combination hd + A 1 0*h0 + (lam-A 0 0)*h1
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  have hh := eq_inv_of_mul_eq_one_right hp
  linarith

#print axioms tMat_det
#print axioms tMat_eigen
#print axioms trace_of_eigen
end
end OSP.Chaos
