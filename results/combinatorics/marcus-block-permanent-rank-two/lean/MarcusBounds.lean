import MarcusBoxes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace OSP.MarcusBounds
noncomputable section

def h5 (x : ℝ) : ℝ :=
  (1-x)^5 + x*(1-x)^4 + x^2*(1-x)^3 + x^3*(1-x)^2 + x^4*(1-x) + x^5

def h6 (x : ℝ) : ℝ :=
  (1-x)^6 + x*(1-x)^5 + x^2*(1-x)^4 + x^3*(1-x)^3
    + x^4*(1-x)^2 + x^5*(1-x) + x^6

theorem h5_poly (x : ℝ) : h5 x = 1 - 4*(x*(1-x)) + 3*(x*(1-x))^2 := by
  unfold h5
  ring

theorem h6_poly (x : ℝ) :
    h6 x = 1 - 5*(x*(1-x)) + 6*(x*(1-x))^2 - (x*(1-x))^3 := by
  unfold h6
  ring

theorem product_rev {x X : ℝ} (hx : 1/2 ≤ x) (h : x ≤ X) :
    X*(1-X) ≤ x*(1-x) := by
  have hh : 0 ≤ (X-x)*(X+x-1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hh]

theorem product_quarter (x : ℝ) : x*(1-x) ≤ 1/4 := by
  nlinarith [sq_nonneg (x-1/2)]

theorem h5_monotone {x X : ℝ} (hx : 1/2 ≤ x) (h : x ≤ X) :
    h5 x ≤ h5 X := by
  rw [h5_poly, h5_poly]
  let S := x*(1-x)
  let T := X*(1-X)
  change 1-4*S+3*S^2 ≤ 1-4*T+3*T^2
  have hp : 0 ≤ (S-T)*(4-3*(S+T)) :=
    mul_nonneg (sub_nonneg.mpr (product_rev hx h))
      (by dsimp [S,T]; linarith [product_quarter x,product_quarter X])
  nlinarith only [hp]

theorem h6_monotone {x X : ℝ} (hx : 1/2 ≤ x) (h : x ≤ X) (hX : X ≤ 1) :
    h6 x ≤ h6 X := by
  rw [h6_poly, h6_poly]
  let S := x*(1-x)
  let T := X*(1-X)
  change 1-5*S+6*S^2-S^3 ≤ 1-5*T+6*T^2-T^3
  have hS : 0 ≤ S := mul_nonneg (by linarith) (by linarith)
  have hT : 0 ≤ T := mul_nonneg (by linarith) (by linarith)
  have hST : 0 ≤ S*T := mul_nonneg hS hT
  have hp : 0 ≤ (S-T)*(5-6*(S+T)+(S^2+S*T+T^2)) :=
    mul_nonneg (sub_nonneg.mpr (product_rev hx h)) (by
      have h₁ : S ≤ 1/4 := product_quarter x
      have h₂ : T ≤ 1/4 := product_quarter X
      nlinarith [sq_nonneg S, sq_nonneg T])
  nlinarith only [hp]

theorem point_lower {x lam b B a c : ℝ}
    (hx : 0 ≤ x) (hxl : x ≤ lam)
    (hbB : b ≤ B)
    (ha : Real.sqrt (1-x) ≤ a) (hc : Real.sqrt B ≤ c) :
    x * max 0 (1-(a+c)^2) - B/2 ≤
      lam * max 0 (1-(Real.sqrt (1-lam)+Real.sqrt b)^2) - b/2 := by
  have hr₁ : Real.sqrt (1-lam) ≤ a :=
    (Real.sqrt_le_sqrt (by linarith : 1-lam ≤ 1-x)).trans ha
  have hr₂ : Real.sqrt b ≤ c := (Real.sqrt_le_sqrt hbB).trans hc
  have hsum : Real.sqrt (1-lam) + Real.sqrt b ≤ a+c := add_le_add hr₁ hr₂
  have hlo : 0 ≤ Real.sqrt (1-lam) + Real.sqrt b :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsquare : (Real.sqrt (1-lam)+Real.sqrt b)^2 ≤ (a+c)^2 :=
    pow_le_pow_left₀ hlo hsum 2
  have hmax : max 0 (1-(a+c)^2) ≤ max 0 (1-(Real.sqrt (1-lam)+Real.sqrt b)^2) :=
    max_le_max le_rfl (by linarith)
  have hprod := mul_le_mul hxl hmax (le_max_left 0 _) (le_trans hx hxl)
  linarith

theorem envelope_upper {m : ℕ} {h hUpper b low : ℝ}
    (hh : 0 ≤ h) (hhU : h ≤ hUpper) (hb : b ≤ 1) (hl : low ≤ b) :
    (1-b)^m*h ≤ (1-low)^m*hUpper := by
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1-b)
    (by linarith : 1-b ≤ 1-low) m
  exact mul_le_mul hp hhU hh (pow_nonneg (by linarith) _)

theorem compare_local_box {m : ℕ} {P Q upper ell rLow r : ℝ}
    (hP : ell ≤ P) (hQ : Q ≤ upper)
    (hell : 0 ≤ ell) (hr : rLow ≤ r)
    (hbound : ell * (2*m*r+4/5-m) ≤ P)
    (hcell : upper ≤ ell ∨ upper ≤ ell*(2*m*rLow+4/5-m)) :
    Q ≤ P := by
  rcases hcell with hcell | hcell
  · exact hQ.trans (hcell.trans hP)
  · have hm : 0 ≤ 2*(m : ℝ) := by positivity
    have hc : 2*m*rLow+4/5-m ≤ 2*m*r+4/5-m := by
      have hh := mul_le_mul_of_nonneg_left hr hm
      linarith
    exact hQ.trans (hcell.trans ((mul_le_mul_of_nonneg_left hc hell).trans hbound))

#print axioms envelope_upper
#print axioms compare_local_box

#print axioms h5_monotone
#print axioms h6_monotone
#print axioms point_lower

end
end OSP.MarcusBounds
