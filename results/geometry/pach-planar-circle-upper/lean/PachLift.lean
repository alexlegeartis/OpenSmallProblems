import PachArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace OSP.Pach
open Real Set
noncomputable section

def inwardDot (p : Plane) (t : ℝ) := 1 - rayDot t p.1 p.2
def inwardDet (p : Plane) (t : ℝ) := sin t*p.1 - cos t*p.2
def liftRay (p : Plane) (t : ℝ) := t+ arctan (inwardDet p t / inwardDot p t)

lemma inwardDot_pos (p : Plane) (h : p.1^2+p.2^2<1) (t : ℝ) :
    0 < inwardDot p t := by
  have e : (rayDot t p.1 p.2)^2+(inwardDet p t)^2=p.1^2+p.2^2 := by
    simp only [rayDot,inwardDet]
    linear_combination (p.1^2+p.2^2)*(cos_sq_add_sin_sq t)
  have hsq : rayDot t p.1 p.2 ^ 2 < 1 := by nlinarith [sq_nonneg (inwardDet p t)]
  simp only [inwardDot]
  by_contra! hn
  nlinarith [mul_nonneg (show 0≤rayDot t p.1 p.2-1 by linarith)
    (show 0≤rayDot t p.1 p.2+1 by linarith)]

lemma liftRay_period (p : Plane) (t : ℝ) : liftRay p (t+2*π)=liftRay p t+2*π := by
  simp only [liftRay,inwardDot,inwardDet,rayDot,cos_add_two_pi,sin_add_two_pi]
  ring

lemma liftRay_direction (p : Plane) (h : p.1^2+p.2^2<1) (t : ℝ) :
    ∃ r : ℝ, 0<r ∧ (circlePoint t).1-p.1=r*(circlePoint (liftRay p t)).1 ∧
      (circlePoint t).2-p.2=r*(circlePoint (liftRay p t)).2 := by
  have ha := inwardDot_pos p h t
  let q := inwardDet p t / inwardDot p t
  let d := √(1+q^2)
  have hd : 0<d := Real.sqrt_pos.2 (by positivity)
  refine ⟨inwardDot p t*d,mul_pos ha hd,?_,?_⟩
  · change cos t-p.1 = inwardDot p t*d*cos (t+arctan q)
    rw [cos_add,cos_arctan,sin_arctan]
    change cos t-p.1=inwardDot p t*d*(cos t*(1/d)-sin t*(q/d))
    field_simp [hd.ne']
    dsimp [q]
    field_simp [ha.ne']
    simp only [inwardDot,inwardDet,rayDot]
    linear_combination p.1 * (cos_sq_add_sin_sq t)
  · change sin t-p.2 = inwardDot p t*d*sin (t+arctan q)
    rw [sin_add,cos_arctan,sin_arctan]
    change sin t-p.2=inwardDot p t*d*(sin t*(1/d)+cos t*(q/d))
    field_simp [hd.ne']
    dsimp [q]
    field_simp [ha.ne']
    simp only [inwardDot,inwardDet,rayDot]
    linear_combination p.2 * (cos_sq_add_sin_sq t)

lemma liftRay_strictMono (p : Plane) (h : p.1^2+p.2^2<1) : StrictMono (liftRay p) := by
  apply strictMono_of_deriv_pos
  intro t
  have ha := inwardDot_pos p h t
  have hB : HasDerivAt (inwardDet p) (rayDot t p.1 p.2) t := by
    have hh := ((hasDerivAt_sin t).mul_const p.1).sub ((hasDerivAt_cos t).mul_const p.2)
    have e : cos t*p.1 - (-sin t)*p.2 = rayDot t p.1 p.2 := by simp [rayDot]
    rw [e] at hh
    exact hh
  have hA : HasDerivAt (inwardDot p) (inwardDet p t) t := by
    have hh := (hasDerivAt_const t (1:ℝ)).sub
      (((hasDerivAt_cos t).mul_const p.1).add ((hasDerivAt_sin t).mul_const p.2))
    have e : 0 - ((-sin t)*p.1+cos t*p.2)=inwardDet p t := by simp [inwardDet]; ring
    rw [e] at hh
    exact hh
  have hQ := hB.div hA ha.ne'
  have hh := (hasDerivAt_id t).add ((hasDerivAt_arctan (inwardDet p t / inwardDot p t)).comp t hQ)
  have hf : HasDerivAt (liftRay p) _ t := hh
  rw [hf.deriv]
  have hrel : rayDot t p.1 p.2=1-inwardDot p t := by simp [inwardDot]
  rw [hrel]
  have he : 1 + (1/(1+(inwardDet p t/inwardDot p t)^2)) *
      (((1-inwardDot p t)*inwardDot p t-inwardDet p t*inwardDet p t)/(inwardDot p t)^2) =
      inwardDot p t/((inwardDot p t)^2+(inwardDet p t)^2) := by
    have hne : (inwardDot p t)^2+(inwardDet p t)^2 ≠0 := by positivity
    have hne' : 1+(inwardDet p t/inwardDot p t)^2 ≠0 := by positivity
    field_simp [ha.ne',hne,hne']
    <;> ring
  rw [he]
  positivity

#print axioms liftRay_strictMono
end
end OSP.Pach
