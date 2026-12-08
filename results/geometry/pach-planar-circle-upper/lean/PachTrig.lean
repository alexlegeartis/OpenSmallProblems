import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace OSP.Pach
open Real
noncomputable section

lemma sum_cos_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c=π) : cos a + cos b + cos c ≤ 3/2 := by
  have hpair : cos a + cos b = 2 * cos ((a+b)/2) * cos ((a-b)/2) := by
    conv_lhs =>
      rw [show a = (a+b)/2+(a-b)/2 by ring, show b = (a+b)/2-(a-b)/2 by ring,
        cos_add, cos_sub]
    ring
  have hmean : cos ((a+b)/2) = sin (c/2) := by
    rw [show (a+b)/2 = π/2-c/2 by linarith, cos_pi_div_two_sub]
  have hpos : 0 < sin (c/2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc' : cos c = 1-2*(sin (c/2))^2 := by
    conv_lhs => rw [show c=2*(c/2) by ring, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (c/2)]
  rw [hpair,hmean,hc']
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr (cos_le_one ((a-b)/2))),
      sq_nonneg (sin (c/2)-1/2)]

lemma gaps_eq_of_sum_cos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c=π) (he : 3/2 ≤ cos a + cos b + cos c) : a=b := by
  have hpair : cos a + cos b = 2 * cos ((a+b)/2) * cos ((a-b)/2) := by
    conv_lhs =>
      rw [show a = (a+b)/2+(a-b)/2 by ring, show b = (a+b)/2-(a-b)/2 by ring,
        cos_add, cos_sub]
    ring
  have hmean : cos ((a+b)/2) = sin (c/2) := by
    rw [show (a+b)/2 = π/2-c/2 by linarith, cos_pi_div_two_sub]
  have hpos : 0 < sin (c/2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc' : cos c = 1-2*(sin (c/2))^2 := by
    conv_lhs => rw [show c=2*(c/2) by ring, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (c/2)]
  rw [hpair,hmean,hc'] at he
  by_contra hn
  have ht : cos ((a-b)/2) < 1 := lt_of_le_of_ne (cos_le_one _) <| by
    intro heq
    have hzero := (cos_eq_one_iff_of_lt_of_lt (x := (a-b)/2) (by linarith) (by linarith)).1 heq
    exact hn (by linarith)
  nlinarith [mul_pos hpos (sub_pos.mpr ht), sq_nonneg (sin (c/2)-1/2)]

def rayDot (u x y : ℝ) := cos u*x + sin u*y

lemma det_cancel (u v w x y : ℝ) :
    sin (w-v) * rayDot u x y + sin (u-w) * rayDot v x y +
      sin (v-u) * rayDot w x y = 0 := by
  simp only [rayDot, sin_sub]
  ring

lemma chord_coeff (g : ℝ) :
    sin (5*π/6-g/2)*cos (π/3+g/2) = cos g/2 - 1/4 := by
  have h := sin_add (5*π/6-g/2) (π/3+g/2)
  have h' := sin_sub (5*π/6-g/2) (π/3+g/2)
  have hs1 : sin (5*π/6-g/2+(π/3+g/2)) = -1/2 := by
    rw [show 5*π/6-g/2+(π/3+g/2)=π/6+π by ring, sin_add_pi, sin_pi_div_six]
    ring
  have hs2 : sin (5*π/6-g/2-(π/3+g/2)) = cos g := by
    rw [show 5*π/6-g/2-(π/3+g/2)=π/2-g by ring, sin_pi_div_two_sub]
  rw [hs1] at h
  rw [hs2] at h'
  linarith

theorem chord_three_gaps (a b c u v w x y : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : a+b+c=π) (hv : v-u=5*π/6-c/2) (hw : w-v=5*π/6-a/2)
    (hu : u+2*π-w=5*π/6-b/2)
    (h₁ : rayDot u x y ≤ cos (π/3+a/2))
    (h₂ : rayDot v x y ≤ cos (π/3+b/2))
    (h₃ : rayDot w x y ≤ cos (π/3+c/2)) : a=b ∧ b=c := by
  have pa : 0 < sin (5*π/6-a/2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have pb : 0 < sin (5*π/6-b/2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have pc : 0 < sin (5*π/6-c/2) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hz := det_cancel u v w x y
  have hbarg : sin (u-w)=sin (5*π/6-b/2) := by
    rw [← hu, show u+2*π-w=(u-w)+2*π by ring, sin_add_two_pi]
  rw [hv,hw,hbarg] at hz
  have hbound := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ pa.le)
    (mul_le_mul_of_nonneg_left h₂ pb.le)) (mul_le_mul_of_nonneg_left h₃ pc.le)
  rw [hz, chord_coeff, chord_coeff, chord_coeff] at hbound
  constructor
  · exact gaps_eq_of_sum_cos a b c ha hb hc hs (by linarith)
  · exact gaps_eq_of_sum_cos b c a hb hc ha (by linarith) (by linarith)

#print axioms chord_three_gaps
end
end OSP.Pach
