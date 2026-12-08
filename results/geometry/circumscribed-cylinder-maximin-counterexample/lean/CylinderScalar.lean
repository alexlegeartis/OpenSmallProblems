import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace OSP.Cylinder
noncomputable section

def s : ℝ := 3/4
def t : ℝ := 4/7

def numerator (b c : ℝ) : ℝ :=
  max 1 (s*b) + max 1 (s*c) + max b s +
  max b (s*c) + max c s + max c (s*b)

theorem numerator_mono (b : ℝ) {c d : ℝ} (h : c ≤ d) :
    numerator b c ≤ numerator b d := by
  unfold numerator
  have hs : 0 ≤ s := by norm_num [s]
  gcongr

theorem numerator_zero {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    numerator b 0 = 2 + max b s + b + s + s*b := by
  have hsb : s*b ≤ 1 := by unfold s; linarith
  have hs : 0 ≤ s := by norm_num [s]
  unfold numerator
  rw [max_eq_left hsb]
  simp [max_eq_right hs,max_eq_left h0,max_eq_right (mul_nonneg hs h0)]
  ring

theorem smallest_chamber_ratio {b c : ℝ} (h0 : 0 ≤ c) (hcb : c ≤ b) (h1 : b ≤ 1) :
    (77:ℝ)/50 ≤ numerator b c / (2*(1+s*b)) := by
  have hb : 0 ≤ b := h0.trans hcb
  have hs : 0 ≤ s := by norm_num [s]
  apply (le_div_iff₀ (show 0 < 2*(1+s*b) by positivity)).mpr
  apply le_trans _ (numerator_mono b h0)
  rw [numerator_zero hb h1]
  rcases le_total b s with h|h
  · rw [max_eq_right h]
    unfold s at *
    nlinarith
  · rw [max_eq_left h]
    unfold s at *
    nlinarith

theorem chamber_ratio_eq :
    numerator s 0 / (2*(1+s*s)) = (77:ℝ)/50 := by
  rw [numerator_zero (by norm_num [s]) (by norm_num [s])]
  norm_num [s]

theorem sign_sum (a b : ℝ) :
    |a+b|+|a-b|+|-a+b|+|-a-b| = 4*max |a| |b| := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total |a| |b| with h|h <;>
    simp (disch := assumption) only [abs_of_nonneg, abs_of_nonpos] at h ⊢ <;>
    simp only [max_eq_left h, max_eq_right h] <;>
    rw [show |-a + b| = |a-b| by rw [← abs_neg (a-b)]; congr 1; ring,
        show |-a-b| = |a+b| by rw [← abs_neg (a+b)]; congr 1; ring] <;>
    (first | rw [abs_of_nonneg (by linarith : 0≤a+b)] | rw [abs_of_nonpos (by linarith : a+b≤0)]) <;>
    (first | rw [abs_of_nonneg (by linarith : 0≤a-b)] | rw [abs_of_nonpos (by linarith : a-b≤0)]) <;>
    linarith

#print axioms smallest_chamber_ratio
#print axioms chamber_ratio_eq
#print axioms sign_sum
end
end OSP.Cylinder
