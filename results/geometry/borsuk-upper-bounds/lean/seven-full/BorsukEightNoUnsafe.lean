import BorsukEightLensChart

open scoped BigOperators
namespace OSP.Borsuk

theorem eight_no_unsafe_below_cap {r A S b B : ℝ} {p : Fin 8 → Fin 7 → ℝ}
    {w a : Fin 8 → ℝ} {x z : Fin 7 → ℝ} {i : Fin 8}
    (hr : 6576/10000 ≤ r) (hr2 : r^2 ≤ 7/16)
    (hw : ∀ j,0≤w j) (hW : ∑ j,w j=1) (hc : ∀ k,∑ j,w j*p j k=0)
    (hp : ∀ j,energy (p j)=r^2) (hDist : ∀ j k,sqDistance (p j) (p k)≤1)
    (hxDist : ∀ j,sqDistance x (p j)≤1)
    (hmin : ∀ j,w i≤w j) (hmax : ∀ j,w j≤w 0) (hqp : 0<w i)
    (hx : ∀ k,x k=A/r*p 0 k+z k) (hz : z=fun k=>∑ j,a j*p j k)
    (hz0 : coordinatesDot z (p 0)=0)
    (hA0 : 0≤A) (hA1 : A≤4331/10000) (hL : energy x≤r^2)
    (hS0 : 0≤S) (hS : energy z=S^2) (hLS : A^2+S^2=energy x)
    (hb : 2*r*b=1-2*r^2) (hB : B^2=r^2-b^2) (hB0 : 0≤B) :
    energy x + r^2 + 2*A*b + 2*(85/1000)*B*S ≤ 1-1/100000 := by
  by_contra! hbad
  have hrP : 0<r := by linarith
  have hA2 : A≤r := (sq_le_sq₀ hA0 hrP.le).1 (by nlinarith only [hLS,hL,sq_nonneg S])
  obtain ⟨hb0,hb1,_,_⟩ := eight_high_scalar_parameters hr hr2 hb hB hB0
  have hSP : 0<S := by
    by_contra! h
    have hz : S=0 := le_antisymm h hS0
    have hAB := mul_le_mul hA1 hb1 hb0 (by norm_num)
    rw [hz] at hbad
    linarith only [hr2,hL,hbad,hAB]
  let u := ((1-energy x-r^2)/2-A*b)/S
  let h := (A/(2*r))/S
  have hu : S*u=(1-energy x-r^2)/2-A*b := by dsimp [u]; field_simp [hSP.ne']
  have hh : S*h=A/(2*r) := by dsimp [h]; field_simp [hSP.ne']
  have h₁ : 1/8 ≤ 1-2*r^2 := by linarith
  have h₂ : 1-2*r^2 ≤ 1081/8000 := by
    have hrr := (sq_le_sq₀ (by norm_num : (0:ℝ)≤6576/10000) hrP.le).2 hr
    linarith
  obtain ⟨_,_,hu0,hu1,hh0,hh1⟩ :=
    eight_high_unsafe_cutoffs hr hr2 hA0 hA1 hA2 hL hS0 hLS hb hB hB0 hbad hu hh
  have hub : S*u=(1-energy x-r^2)/2-A*(1-2*r^2)/(2*r) := by
    rw [hu]
    field_simp [hrP.ne']
    linear_combination -A*hb
  have hrep (k : Fin 7) : x k=A/r*p 0 k+0*(0:Fin 7→ℝ) k+z k := by simpa using hx k
  have hdot (j : Fin 8) : coordinatesDot (0:Fin 7→ℝ) (p j)=0 := by simp [coordinatesDot]
  have width := eight_lens_width hrP hSP hw hW hc hp hDist hxDist hmin hmax h₁ h₂ hqp
    hrep hdot hz hz0 hub hh hh0 hh1 hu0 hu1
  linarith only [width,hS]

#print axioms eight_no_unsafe_below_cap
end OSP.Borsuk
