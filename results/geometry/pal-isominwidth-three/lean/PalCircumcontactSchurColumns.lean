import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OSP.PalCircumcontact
noncomputable section

def twoQuad (a b c x y : ℝ) : ℝ := a*x^2+2*b*x*y+c*y^2

theorem schur_two_sided (a b c k l x y L U : ℝ) (hL : 0<L) (hU : 0<U)
    (h0 : ∀ z w : ℝ, L*(z^2+w^2)≤twoQuad a b c z w ∧ twoQuad a b c z w≤U*(z^2+w^2))
    (hX : a*x+b*y=k) (hY : b*x+c*y=l) :
    (k^2+l^2)/U≤k*x+l*y ∧ k*x+l*y≤(k^2+l^2)/L ∧
    x^2+y^2≤(k^2+l^2)/L^2 := by
  have he : twoQuad a b c x y=k*x+l*y := by
    unfold twoQuad
    linear_combination x*hX+y*hY
  have hh := (h0 x y).1
  rw [he] at hh
  have hu : k*x+l*y≤(k^2+l^2)/L := by
    apply (le_div_iff₀ hL).2
    have H := add_nonneg (sq_nonneg (k-L*x)) (sq_nonneg (l-L*y))
    have HL := mul_le_mul_of_nonneg_left hh hL.le
    nlinarith only [H,HL]
  have hnorm : x^2+y^2≤(k^2+l^2)/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    have hu' := (le_div_iff₀ hL).1 hu
    have hl := mul_le_mul_of_nonneg_left hh hL.le
    nlinarith only [hu',hl]
  refine ⟨?_,hu,hnorm⟩
  have hz := (h0 (x-k/U) (y-l/U)).1
  have htemp : 0≤twoQuad a b c (x-k/U) (y-l/U) := (by positivity : 0≤L*((x-k/U)^2+(y-l/U)^2)).trans hz
  have H := (h0 (k/U) (l/U)).2
  have he' : twoQuad a b c (x-k/U) (y-l/U) =
      twoQuad a b c (k/U) (l/U)+(k*x+l*y)-2*((k^2+l^2)/U) := by
    unfold twoQuad
    linear_combination (x-2*k/U)*hX+(y-2*l/U)*hY
  have hf : U*((k/U)^2+(l/U)^2)=(k^2+l^2)/U := by field_simp
  rw [he'] at htemp
  rw [hf] at H
  linarith only [htemp,H]

theorem schur_cross_tail (x y k l t v L : ℝ) (hL : 0<L) (hn : x^2+y^2≤(k^2+l^2)/L^2)
    (hT : t^2+v^2=k^2+l^2) :
    |x*t+y*v|≤(k^2+l^2)/L := by
  have hG : 0≤k^2+l^2 := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg hG hL.le)).1
  rw [sq_abs,div_pow]
  have hh : (x*t+y*v)^2≤(x^2+y^2)*(t^2+v^2) := by nlinarith only [sq_nonneg (x*v-y*t)]
  rw [hT] at hh
  apply hh.trans
  have h := mul_le_mul_of_nonneg_right hn hG
  convert h using 1
  field_simp

theorem schur_column_bounds (m a b c g k x y z L U v t s f : ℝ) (hx : 0<x) (hL : 0<L) (hU : 0<U)
    (hN : ∀ X Y : ℝ, L*(X^2+Y^2)≤twoQuad a b c X Y ∧ twoQuad a b c X Y≤U*(X^2+Y^2))
    (hX : m*x+g*y+k*z=1) (hY : g*x+a*y+b*z=0) (hZ : k*x+b*y+c*z=0)
    (hV : v=x*t+y*s+z*f) (hT : s^2+f^2=g^2+k^2) :
    m-(g^2+k^2)/L≤1/x ∧ 1/x≤m-(g^2+k^2)/U ∧ |v|/x≤|t|+(g^2+k^2)/L := by
  let Y := -y/x
  let Z := -z/x
  have hy : a*Y+b*Z=g := by
    dsimp [Y,Z]
    field_simp
    linear_combination -hY
  have hz : b*Y+c*Z=k := by
    dsimp [Y,Z]
    field_simp
    linear_combination -hZ
  have hP : m-(g*Y+k*Z)=1/x := by
    dsimp [Y,Z]
    field_simp
    linear_combination hX
  obtain ⟨h1,h2,h3⟩ := schur_two_sided a b c g k Y Z L U hL hU hN hy hz
  refine ⟨by linarith only [hP,h2],by linarith only [hP,h1],?_⟩
  have htail := schur_cross_tail Y Z g k s f L hL h3 hT
  have he : v/x=t-(Y*s+Z*f) := by
    dsimp [Y,Z]
    field_simp
    linear_combination hV
  rw [show |v|/x=|v/x| by rw [abs_div,abs_of_pos hx],he]
  exact (abs_sub _ _).trans (add_le_add_right htail _)

#print axioms schur_column_bounds
#print axioms schur_two_sided
#print axioms schur_cross_tail
end
end OSP.PalCircumcontact
