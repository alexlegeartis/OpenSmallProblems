import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
namespace OSP.Chaos
noncomputable section

def pellPair (D c b : ℕ) : ℕ → ℕ × ℕ
 | 0 => (1,0)
 | n+1 => let p := pellPair D c b n
   (p.1*c+D*p.2*b,p.1*b+p.2*c)
def cn (D c b n : ℕ) := (pellPair D c b n).1
def bn (D c b n : ℕ) := (pellPair D c b n).2
def unit (D c b : ℕ) : ℝ := c+b*Real.sqrt D
def conjUnit (D c b : ℕ) : ℝ := c-b*Real.sqrt D
def Pell (D c b : ℕ) : Prop := c^2 = D*b^2+1

theorem pell_pos_left (D c b : ℕ) (hc : 0<c) (n : ℕ) : 0 < cn D c b n := by
  induction n with
  | zero => simp [cn,pellPair]
  | succ n ih =>
    change 0 < cn D c b n * c + D * bn D c b n * b
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ih hc) (Nat.le_add_right _ _)

theorem pell_pos_right (D c b : ℕ) (hc : 0<c) (hb : 0<b) (n : ℕ) :
    0 < bn D c b (n+1) := by
  change 0 < cn D c b n * b + bn D c b n * c
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (pell_pos_left D c b hc n) hb) (Nat.le_add_right _ _)

theorem realPell {D c b : ℕ} (h : Pell D c b) :
    (c:ℝ)^2 - (D:ℝ)*(b:ℝ)^2 = 1 := by
  have h' : (c:ℝ)^2 = (D:ℝ)*(b:ℝ)^2+1 := by exact_mod_cast h
  linarith

theorem pell_next {D c b : ℕ} (h : Pell D c b) (n : ℕ) :
    Pell D (cn D c b n) (bn D c b n) := by
  induction n with
  | zero => simp [Pell,cn,bn,pellPair]
  | succ n ih =>
    have h' := realPell h
    have hi := realPell ih
    have H : (((cn D c b n:ℕ):ℝ)*(c:ℝ)+(D:ℝ)*(bn D c b n:ℝ)*(b:ℝ))^2 =
      (D:ℝ)*(((cn D c b n:ℕ):ℝ)*(b:ℝ)+(bn D c b n:ℝ)*(c:ℝ))^2+1 := by
      linear_combination ((c:ℝ)^2-(D:ℝ)*(b:ℝ)^2)*hi+h'
    change (cn D c b n*c+D*bn D c b n*b)^2 =
      D*(cn D c b n*b+bn D c b n*c)^2+1
    exact_mod_cast H

theorem pell_power (D c b : ℕ) (n : ℕ) :
    unit D (cn D c b n) (bn D c b n) = unit D c b ^ n := by
  induction n with
  | zero => norm_num [unit,cn,bn,pellPair]
  | succ n ih =>
    rw [pow_succ,← ih]
    have hd : (Real.sqrt (D:ℝ))^2 = D := Real.sq_sqrt (by positivity)
    unfold unit
    change ((cn D c b n*c+D*bn D c b n*b : ℕ):ℝ) +
        ((cn D c b n*b+bn D c b n*c : ℕ):ℝ)*Real.sqrt D = _
    push_cast
    linear_combination -(bn D c b n:ℝ)*(b:ℝ)*hd

theorem pell_unit_inverse {D c b : ℕ} (h : Pell D c b) :
    unit D c b * conjUnit D c b = 1 := by
  have hd : (Real.sqrt (D:ℝ))^2 = D := Real.sq_sqrt (by positivity)
  unfold unit conjUnit
  linear_combination realPell h - (b:ℝ)^2*hd

theorem unit_gt_one {D c b : ℕ} (hD : 0<D) (hc : 0<c) (hb : 0<b) :
    1 < unit D c b := by
  unfold unit
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hh : 0 < (b:ℝ)*Real.sqrt D := by positivity
  linarith

theorem pell_conj_power {D c b : ℕ} (h : Pell D c b) (n : ℕ) :
    conjUnit D (cn D c b n) (bn D c b n) = (unit D c b ^ n)⁻¹ := by
  have hh := pell_unit_inverse (pell_next h n)
  rw [pell_power] at hh
  exact eq_inv_of_mul_eq_one_right hh

theorem pell_trace_formula {D c b : ℕ} (h : Pell D c b) (n : ℕ) :
    (2:ℝ)*cn D c b n = unit D c b^n + (unit D c b^n)⁻¹ := by
  rw [← pell_conj_power h, ← pell_power D c b n]
  unfold unit conjUnit
  ring

def rootVal (D c b a : ℕ) : ℝ := ((c:ℝ)-a+b*Real.sqrt D)/c

theorem rootVal_injective {D c b : ℕ} (hc : 0<c) :
    Function.Injective (rootVal D c b) := by
  intro a z h
  have hc' : (c:ℝ) ≠ 0 := by positivity
  unfold rootVal at h
  rw [div_left_inj' hc'] at h
  exact_mod_cast (show (a:ℝ) = z by linarith)

theorem rootVal_conjugate_range {D c b a : ℕ} (h : Pell D c b)
    (hc : 0<c) (hb : 0<b) (ha : 0<a) (ha' : a<c) :
    -(1:ℝ) < ((c:ℝ)-a-b*Real.sqrt D)/c ∧ ((c:ℝ)-a-b*Real.sqrt D)/c < 0 := by
  have hc' : 0 < (c:ℝ) := by positivity
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha₂ : (a:ℝ) < c := by exact_mod_cast ha'
  have hb₁ : 0 ≤ (b:ℝ)*Real.sqrt D := by positivity
  have hd : (Real.sqrt (D:ℝ))^2 = D := Real.sq_sqrt (by positivity)
  have hp : ((c:ℝ))^2 - ((b:ℝ)*Real.sqrt D)^2 = 1 := by
    linear_combination realPell h - (b:ℝ)^2*hd
  have hbc : (b:ℝ)*Real.sqrt D < c := by nlinarith
  have hcb : (c:ℝ)-1 < (b:ℝ)*Real.sqrt D := by
    have ha₃ : (c:ℝ) ≥ 2 := by exact_mod_cast (show 2≤c by omega)
    nlinarith
  constructor
  · apply (lt_div_iff₀ hc').2
    nlinarith
  · apply (div_lt_iff₀ hc').2
    linarith

#print axioms pell_power
#print axioms pell_trace_formula
#print axioms rootVal_conjugate_range
end
end OSP.Chaos
