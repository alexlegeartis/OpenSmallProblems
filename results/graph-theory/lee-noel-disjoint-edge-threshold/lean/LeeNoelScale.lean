import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import LeeNoelHolder
namespace OSP.LeeNoel
noncomputable section
open Set

structure Profile where
  x : ℝ
  a : ℝ
  b : ℝ

def p (z : Profile) := (1+z.x)/2
def A (z : Profile) := 8*z.a
def B (z : Profile) := 8*z.b
def S (x : ℝ) := Real.log (P x)
def U (x : ℝ) := -Real.log (Q x)

def scaleX (z : Profile) (v : ℝ) : ℝ := (1-v)*(1+z.x)-1
def scaleA (z : Profile) (v : ℝ) : ℝ := (1-v)^3*z.a
def scaleB (z : Profile) (v : ℝ) : ℝ :=
  (1-v)^3*z.b + v*(1-v)^2*(z.a+z.b+2-3*p z) +
    3*v^2*(1-v)*(1-p z) + v^3
def scale (z : Profile) (v : ℝ) : Profile := ⟨scaleX z v,scaleA z v,scaleB z v⟩
def normalizedRate (z : Profile) (v : ℝ) : ℝ :=
  Real.log (8*scaleB z v)/U (scaleX z v)
def redOnPath (z : Profile) (v : ℝ) : ℝ :=
  Real.log (8*scaleA z v)+S (scaleX z v)*normalizedRate z v

def D (z : Profile) (r : ℝ) := (z.a+z.b+2-3*p z)/z.b-3+r*p z/(1-p z)
def E (z : Profile) (r : ℝ) := -(3+r)+S z.x/U z.x*D z r

theorem S_pos {x : ℝ} (hx : 0 < x) : 0 < S x := by unfold S P; exact Real.log_pos (by linarith)
theorem U_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < U x := by
  unfold U Q
  exact neg_pos.mpr (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
theorem S_lt_U {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : S x < U x := by
  unfold S U
  have hP := P_pos (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)
  have hQ := Q_pos (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)
  have hh : Real.log (P x*Q x) < 0 := Real.log_neg (mul_pos hP hQ) (by unfold P Q; nlinarith [sq_pos_of_pos hx.1])
  rw [Real.log_mul hP.ne' hQ.ne'] at hh
  linarith

def Balanced (z : Profile) (r : ℝ) : Prop :=
  z.a = P z.x^(-r)/8 ∧ z.b = Q z.x^(-r)/8

theorem D_gap {z : Profile} {r : ℝ} (hx : z.x ∈ Icc ((1:ℝ)/10) (1/3))
    (hr : r ∈ Icc 0 R) (hz : Balanced z r) :
    D z r-(3+r) ≤ (-12+3*R)*z.x := by
  have hx' : z.x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hx0 : 0 ≤ z.x := by linarith [hx.1]
  have hP := P_pos hx'
  have hQ := Q_pos hx'
  have hQ1 : Q z.x ≤ 1 := by unfold Q; linarith
  have hPQ : Q z.x / P z.x ≤ 1 := (div_le_one₀ hP).2 (by unfold Q P; linarith)
  have ha : 0 < z.a := by rw [hz.1]; exact div_pos (Real.rpow_pos_of_pos hP _) (by norm_num)
  have hb : 0 < z.b := by rw [hz.2]; exact div_pos (Real.rpow_pos_of_pos hQ _) (by norm_num)
  have hb_inv : z.b⁻¹ = 8*Q z.x^r := by
    rw [hz.2, inv_div, Real.rpow_neg hQ.le]
    simp [div_eq_mul_inv]
  have hquot : z.a/z.b = (Q z.x/P z.x)^r := by
    rw [div_eq_mul_inv, hb_inv, hz.1, Real.div_rpow hQ.le hP.le, Real.rpow_neg hP.le]
    ring
  have hrat : r*p z/(1-p z)-r = 2*r*z.x/Q z.x := by
    have hq : 1-p z = Q z.x/2 := by unfold p Q; ring
    rw [hq, div_div_eq_mul_div, sub_eq_iff_eq_add]
    apply (div_eq_iff hQ.ne').2
    rw [add_mul, div_mul_cancel₀ _ hQ.ne']
    unfold p Q
    ring
  have hid : D z r-(3+r) = (Q z.x/P z.x)^r+4*(1-3*z.x)*Q z.x^r-5+2*r*z.x/Q z.x := by
    unfold D
    rw [show (z.a+z.b+2-3*p z)/z.b-3+r*p z/(1-p z)-(3+r) =
      (z.a+z.b+2-3*p z)/z.b-6+(r*p z/(1-p z)-r) by ring, hrat]
    simp only [sub_div, add_div, hquot, div_self hb.ne']
    rw [div_eq_mul_inv (2:ℝ), div_eq_mul_inv (3*p z), hb_inv]
    unfold p
    ring
  have h1 : (Q z.x/P z.x)^r ≤ 1 := Real.rpow_le_one (div_nonneg hQ.le hP.le) hPQ hr.1
  have h2 : Q z.x^r ≤ 1 := Real.rpow_le_one hQ.le hQ1 hr.1
  have h3 : 4*(1-3*z.x)*Q z.x^r ≤ 4*(1-3*z.x) := by
    simpa using mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(1-3*z.x) by linarith [hx.2])
  have h4 : 2*r*z.x/Q z.x ≤ 3*R*z.x := by
    apply (div_le_iff₀ hQ).2
    have hQ' : (2:ℝ)/3 ≤ Q z.x := by unfold Q; linarith [hx.2]
    calc
      2*r*z.x ≤ 2*R*z.x := by gcongr; exact hr.2
      _ = 3*R*z.x*(2/3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ' (by exact mul_nonneg (mul_nonneg (by norm_num) (by norm_num [R])) hx0)
  rw [hid]
  linarith

theorem E_gap {z : Profile} {r : ℝ} (hx : z.x ∈ Icc ((1:ℝ)/10) (1/3))
    (hr : r ∈ Icc 0 R) (hz : Balanced z r) : E z r ≤ -609/1000 := by
  have hx' : z.x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hS : 0 < S z.x := S_pos hx'.1
  have hU : 0 < U z.x := U_pos hx'
  have hfrac : 0 ≤ S z.x/U z.x := div_nonneg hS.le hU.le
  have hfrac' : S z.x/U z.x ≤ 1 := (div_le_one₀ hU).2 (S_lt_U hx').le
  have hD := D_gap hx hr hz
  have hrg : 0 ≤ r := hr.1
  have hh : (-12+3*R)*z.x ≤ -609/1000 := by
    norm_num [R]
    linarith [hx.1]
  unfold E
  by_cases hd : 0 ≤ D z r
  · have hprod := mul_le_mul_of_nonneg_right hfrac' hd
    linarith
  · have hprod := mul_nonpos_of_nonneg_of_nonpos hfrac (le_of_not_ge hd)
    linarith

/-- Slightly stronger than making blue exactly equal: tilt by a controlled extra slope. -/
def tilt (z : Profile) (r : ℝ) := D z r / U z.x + 1/4

theorem tilt_two_margins {z : Profile} {r : ℝ} (hx : z.x ∈ Icc ((1:ℝ)/10) (1/3))
    (hr : r ∈ Icc 0 R) (hz : Balanced z r) :
    -(3+r)+S z.x * tilt z r < -1/4 ∧ D z r - U z.x * tilt z r ≤ -1/40 := by
  have hx' : z.x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hU := U_pos hx'
  have hE := E_gap hx hr hz
  have hS1 : S z.x ≤ 1 := by
    unfold S P
    exact (Real.log_le_sub_one_of_pos (by linarith [hx.1])).trans (by linarith [hx.2])
  have hU1 : 1/10 ≤ U z.x := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < Q z.x by unfold Q; linarith [hx.2])
    unfold U Q at *
    linarith [hx.1]
  constructor
  · unfold tilt E at *
    rw [mul_add, show S z.x * (D z r / U z.x) = S z.x/U z.x * D z r by simp [div_eq_mul_inv]; ring]
    linarith
  · unfold tilt
    rw [mul_add, mul_div_cancel₀ _ hU.ne']
    linarith

def redLog (z : Profile) (r : ℝ) := Real.log (A z) + r*S z.x
def blueLog (z : Profile) (r : ℝ) := Real.log (B z) - r*U z.x

theorem scale_zero (z : Profile) : scale z 0 = z := by
  cases z
  simp [scale,scaleA,scaleB,scaleX]

def dB (z : Profile) (v : ℝ) : ℝ :=
  -3*(1-v)^2*z.b + ((1-v)^2-2*v*(1-v))*(z.a+z.b+2-3*p z) +
    (6*v*(1-v)-3*v^2)*(1-p z)+3*v^2

theorem deriv_scaleB (z : Profile) (v : ℝ) : HasDerivAt (scaleB z) (dB z v) v := by
  have hv := hasDerivAt_id v
  have h1 := hv.const_sub 1
  have ha := (h1.pow 3).mul_const z.b
  have hb := (hv.mul (h1.pow 2)).mul_const (z.a+z.b+2-3*p z)
  have hc := ((hv.pow 2).const_mul 3).mul h1 |>.mul_const (1-p z)
  have h := ((ha.add hb).add hc).add (hv.pow 3)
  convert! h using 1 <;> norm_num [dB,scaleB,id] <;> ring

def dRed (z : Profile) (r d v : ℝ) : ℝ :=
  -3/(1-v) + d*S (scaleX z v) - (r+d*v)/(1-v)

def dBlue (z : Profile) (r d v : ℝ) : ℝ :=
  dB z v/scaleB z v - d*U (scaleX z v) +
    (r+d*v)*(1+z.x)/Q (scaleX z v)

theorem derivative_red_path (z : Profile) (r d v : ℝ) (hv : v < 1)
    (hA : 0 < z.a) (hP : 0 < P (scaleX z v)) :
    HasDerivAt (fun v => redLog (scale z v) (r+d*v)) (dRed z r d v) v := by
  have hna : (1-v) ≠ 0 := sub_ne_zero.mpr (Ne.symm hv.ne)
  have hnA : (8*(1-v)^3*z.a) ≠ 0 := (mul_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hv) 3)) hA).ne'
  have hx := ((hasDerivAt_id v).const_sub 1).mul_const (1+z.x) |>.sub_const 1
  have ha := (((hasDerivAt_id v).const_sub 1).pow 3).const_mul 8 |>.mul_const z.a
  have hlogA := ha.log hnA
  have hlogP := (hx.const_add 1).log hP.ne'
  have hr := ((hasDerivAt_id v).const_mul d).const_add r
  have h := hlogA.add (hr.mul hlogP)
  unfold dRed
  convert! h using 1
  · funext w
    simp [redLog, A, S, P, scale, scaleA, scaleX, mul_assoc]
  · dsimp [S,P,scaleX]
    have hn := (show 1+z.x ≠ 0 by
      intro he
      have : P (scaleX z v) = 0 := by unfold P scaleX; rw [he]; ring
      exact hP.ne' this)
    field_simp [hna,hA.ne',hn]
    norm_num
    ring

theorem derivative_blue_path (z : Profile) (r d v : ℝ)
    (hB : 0 < scaleB z v) (hQ : 0 < Q (scaleX z v)) :
    HasDerivAt (fun v => blueLog (scale z v) (r+d*v)) (dBlue z r d v) v := by
  have hx := ((hasDerivAt_id v).const_sub 1).mul_const (1+z.x) |>.sub_const 1
  have hlogB := ((deriv_scaleB z v).const_mul 8).log (mul_pos (by norm_num) hB).ne'
  have hlogQ := ((hx.const_sub 1).log hQ.ne').neg
  have hr := ((hasDerivAt_id v).const_mul d).const_add r
  have h := hlogB.sub (hr.mul hlogQ)
  convert! h using 1
  simp only [dBlue,U,Q,scaleX,id_eq,one_mul,mul_one,neg_mul,neg_div,neg_neg,Pi.neg_apply]
  rw [show 8*dB z v/(8*scaleB z v) = dB z v/scaleB z v by ring]
  ring

theorem dRed_zero (z : Profile) (r d : ℝ) :
    dRed z r d 0 = -(3+r)+S z.x*d := by
  have hx : scaleX z 0 = z.x := by unfold scaleX; ring
  simp [dRed,hx]
  ring

theorem dBlue_zero {z : Profile} (hx : z.x < 1) (hb : z.b ≠ 0) (r d : ℝ) :
    dBlue z r d 0 = D z r-U z.x*d := by
  have hq : Q z.x ≠ 0 := by unfold Q; linarith
  have hx0 : scaleX z 0 = z.x := by unfold scaleX; ring
  have hB : scaleB z 0 = z.b := by simp [scaleB]
  simp only [dBlue,hx0,hB,dB,sub_zero,one_pow,zero_mul,sub_zero,zero_pow (show (2:ℕ) ≠ 0 by decide),
    add_zero,mul_zero,neg_mul,mul_one,one_mul]
  unfold D
  have hpq : 1-p z = Q z.x/2 := by unfold p Q; ring
  have hratio : r*p z/(1-p z) = r*(1+z.x)/Q z.x := by
    rw [hpq, div_div_eq_mul_div]
    unfold p
    ring
  rw [hratio]
  simp only [add_div, sub_div, neg_div]
  rw [show (3*z.b/z.b) = 3 by field_simp [hb]]
  ring

#print axioms derivative_red_path
#print axioms derivative_blue_path
#print axioms dBlue_zero
#print axioms tilt_two_margins
#print axioms E_gap
#print axioms D_gap
end
end OSP.LeeNoel
