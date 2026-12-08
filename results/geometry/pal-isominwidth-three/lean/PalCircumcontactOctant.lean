import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OSP.PalCircumcontact
noncomputable section

def quad3 (m n l t u v x y z : ℝ) : ℝ :=
    m*x^2+n*y^2+l*z^2+2*(t*y*z+u*z*x+v*x*y)

theorem octant_expand (m n l t u v p σ τ ρ x y z : ℝ)
    (hσ : σ^2=1) (hτ : τ^2=1) (hρ : ρ^2=1) (hp : p=σ*τ*ρ) :
    quad3 m n l t u v (σ*(1+x)) (τ*(1+y)) (ρ*(1+z)) -
      2*(t*σ*(1+x)+u*τ*(1+y)+v*ρ*(1+z)) - (m+n+l) =
    2*(p-1)*(t*σ+u*τ+v*ρ) +
      2*((m-t*σ+p*(u*τ+v*ρ))*x+
         (n-u*τ+p*(t*σ+v*ρ))*y+
         (l-v*ρ+p*(t*σ+u*τ))*z) +
    quad3 m n l t u v (σ*x) (τ*y) (ρ*z) := by
  have h1 : τ*ρ=p*σ := by rw [hp]; linear_combination -(τ*ρ)*hσ
  have h2 : ρ*σ=p*τ := by rw [hp]; linear_combination -(ρ*σ)*hτ
  have h3 : σ*τ=p*ρ := by rw [hp]; linear_combination -(σ*τ)*hρ
  unfold quad3
  linear_combination m*(1+2*x)*hσ+n*(1+2*y)*hτ+l*(1+2*z)*hρ+
    2*t*(1+y+z)*h1+2*u*(1+z+x)*h2+2*v*(1+x+y)*h3

theorem negative_octant_simplex (m n l t u v σ τ ρ x y z : ℝ)
    (hσ : σ^2=1) (hτ : τ^2=1) (hρ : ρ^2=1) (hp : σ*τ*ρ= -1)
    (hK : quad3 m n l t u v (σ*(1+x)) (τ*(1+y)) (ρ*(1+z)) -
      2*(t*σ*(1+x)+u*τ*(1+y)+v*ρ*(1+z)) ≤ m+n+l)
    (hQ : 0≤quad3 m n l t u v (σ*x) (τ*y) (ρ*z)) :
    let s := t*σ+u*τ+v*ρ
    (m-s)*x+(n-s)*y+(l-s)*z≤2*s := by
  dsimp
  have h := octant_expand m n l t u v (-1) σ τ ρ x y z hσ hτ hρ hp.symm
  nlinarith only [hK,hQ,h]

theorem positive_octant_empty (m n l t u v σ τ ρ x y z : ℝ)
    (hσ : σ^2=1) (hτ : τ^2=1) (hρ : ρ^2=1) (hp : σ*τ*ρ=1)
    (hM : 0<m-t*σ+u*τ+v*ρ) (hN : 0≤n-u*τ+t*σ+v*ρ) (hL : 0≤l-v*ρ+t*σ+u*τ)
    (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hK : quad3 m n l t u v (σ*(1+x)) (τ*(1+y)) (ρ*(1+z)) -
      2*(t*σ*(1+x)+u*τ*(1+y)+v*ρ*(1+z)) ≤ m+n+l)
    (hQ : 0≤quad3 m n l t u v (σ*x) (τ*y) (ρ*z)) : False := by
  have h := octant_expand m n l t u v 1 σ τ ρ x y z hσ hτ hρ hp.symm
  have h1 := mul_pos hM hx
  have h2 := mul_nonneg hN hy
  have h3 := mul_nonneg hL hz
  nlinarith only [h,hK,hQ,h1,h2,h3]

theorem triple_octant_denom_lower (E a b c : ℝ) (hE : E≤1) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hS : a+b+c=E) : (1-E)^2≤(1-E+a)*(1-E+b)*(1-E+c) := by
  have h := mul_nonneg (sub_nonneg.mpr hE) (show 0≤a*b+a*c+b*c by positivity)
  have h' : 0≤a*b*c := by positivity
  nlinarith only [h,h',show (1-E)^2*(a+b+c-E)=0 by rw [hS,sub_self,mul_zero]]

theorem four_positive_cubes (a b c d L : ℝ) (hL : 0≤L) (ha : |a|≤L) (hb : |b|≤L)
    (hc : |c|≤L) (hd : |d|≤L) (hS : a+b+c+d=0) :
    (max 0 a)^3 + (max 0 b)^3 + (max 0 c)^3 + (max 0 d)^3≤2*L^3 := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  rcases abs_le.mp hc with ⟨hc0,hc1⟩
  rcases abs_le.mp hd with ⟨hd0,hd1⟩
  have h1 : max 0 a+max 0 b+max 0 c+max 0 d≤2*L := by
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
      rcases le_total 0 c with hc|hc <;> rcases le_total 0 d with hd|hd <;>
      simp_all only [max_eq_right,max_eq_left] <;> linarith
  have hbnd (x : ℝ) (h : x≤L) : (max 0 x)^3≤L^2*max 0 x := by
    have h0 : 0≤max 0 x := le_max_left _ _
    have h1' : max 0 x≤L := max_le hL h
    have hh := mul_le_mul_of_nonneg_right ((sq_le_sq₀ h0 hL).2 h1') h0
    push_cast
    nlinarith only [hh]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
  linarith only [hbnd a ha1,hbnd b hb1,hbnd c hc1,hbnd d hd1,
    show L^2*(max 0 a+max 0 b+max 0 c+max 0 d)≤2*L^3 by nlinarith only [h2]]

#print axioms four_positive_cubes
#print axioms positive_octant_empty
#print axioms negative_octant_simplex
#print axioms triple_octant_denom_lower
end
end OSP.PalCircumcontact
