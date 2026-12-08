import LeeNoelMonotonic
import LeeNoelNumeric
namespace OSP.LeeNoel
noncomputable section
open Set

def rz (x : ℝ) := (2+Real.sqrt (1-3*x))/6
def triLower (z : ℝ) := 48*z^2*(1-2*z)

theorem triLower_antitone : AntitoneOn triLower (Ici (1/3:ℝ)) := by
  have hd (z : ℝ) : HasDerivAt triLower (96*z*(1-3*z)) z := by
    have hh := (((hasDerivAt_id z).pow 2).const_mul 48).mul
      (((hasDerivAt_id z).const_mul 2).const_sub 1)
    convert! hh using 1 <;> norm_num [triLower,id] <;> ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun z _ => (hd z).continuousAt.continuousWithinAt
  · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(hd z).deriv]
    have hz' : (1/3:ℝ) ≤ z := interior_subset hz
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem rz_ge (x : ℝ) : 1/3 ≤ rz x := by unfold rz; linarith [Real.sqrt_nonneg (1-3*x)]

theorem rz_antitone : Antitone rz := by
  intro x y h
  unfold rz
  gcongr

theorem rational_red_bound {x A B r x₀ z₀ r₀ : ℝ} (hx : x₀ ≤ x) (hx₀ : 0 ≤ x₀)
    (hr : r₀ ≤ r) (hr₀ : 0 ≤ r₀)
    (hz : rz x₀ ≤ z₀) (hA : triLower (rz x) ≤ A)
    (hnum : 1 < triLower z₀ * P x₀^r₀) : ¬ weak x A B r := by
  intro h
  have h₁ : triLower z₀ ≤ A :=
    (triLower_antitone (rz_ge x) ((rz_ge x₀).trans hz) ((rz_antitone hx).trans hz)).trans hA
  have hP₀ : 1 ≤ P x₀ := by unfold P; linarith
  have hPx : P x₀ ≤ P x := by unfold P; linarith
  have hP₀' : 0 < P x₀ := zero_lt_one.trans_le hP₀
  have hpx' : 0 < P x := hP₀'.trans_le hPx
  have ha : 0 ≤ triLower z₀ := by
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (Real.rpow_pos_of_pos hP₀' r₀).le
    linarith
  have hh : P x₀^r₀ ≤ P x^r :=
    (Real.rpow_le_rpow hP₀'.le hPx hr₀).trans (Real.rpow_le_rpow_of_exponent_le (hP₀.trans hPx) hr)
  have := hnum.trans_le (mul_le_mul h₁ hh (Real.rpow_pos_of_pos hP₀' r₀).le (ha.trans h₁))
  exact (not_lt_of_ge h.1) this

theorem goodman_excludes {x A B r x₀ r₀ : ℝ} (hx : 0 < x) (hxx₀ : x ≤ x₀) (hx₀ : x₀ < 1)
    (hr : r ∈ Icc 0 r₀) (hAB : 2+6*x^2 ≤ A+B)
    (hnum : 2*avg r₀ x₀ < 2+6*x₀^2) : ¬ weak x A B r := by
  intro h
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hxx₀.trans_lt hx₀⟩
  have hred := h.1
  have hblue := h.2
  unfold red at hred
  unfold blue at hblue
  have hP := P_pos hx'
  have hQ := Q_pos hx'
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hP _), one_div, ← Real.rpow_neg hP.le] at hred
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hQ _), one_div, ← Real.rpow_neg hQ.le] at hblue
  have hA : A+B ≤ 2*avg r x := by unfold avg; linarith
  have hge : 3 ≤ (avg r x-1)/x^2 := (le_div_iff₀ (sq_pos_of_pos hx)).2 (by linarith)
  have hmono := avg_sub_one_div_sq_mono hr.1 hx hxx₀ hx₀
  have hmono' : (avg r x₀-1)/x₀^2 ≤ (avg r₀ x₀-1)/x₀^2 :=
    div_le_div_of_nonneg_right (sub_le_sub_right (avg_mono_exponent ⟨hx.le.trans hxx₀,hx₀⟩ hr.1 hr.2) 1) (sq_nonneg _)
  have ht := (le_div_iff₀ (sq_pos_of_pos (hx.trans_le hxx₀))).1 ((hge.trans hmono).trans hmono')
  linarith

theorem final_lower_bracket {x A B r : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/3))
    (hr : 5/3 ≤ r) (hAB : 2+6*x^2 ≤ A+B) (hA : triLower (rz x) ≤ A)
    (hc : weak x A B r) : 1964/1000 < r := by
  have hs₁ : rz (14/100) ≤ 460263/1000000 := by
    have h := Real.sqrt_le_iff.mpr
      (show (0:ℝ) ≤ 6*(460263/1000000)-2 ∧ 1-3*(14/100) ≤ (6*(460263/1000000)-2)^2 by norm_num)
    unfold rz
    linarith
  have hx₁ : x < 14/100 := by
    by_contra! h
    exact (rational_red_bound h (by norm_num) hr (by norm_num) hs₁ hA red_num_1) hc
  have hr₁ : 1961/1000 < r := by
    by_contra! h
    exact (goodman_excludes hx.1 hx₁.le (by norm_num) ⟨by linarith, h⟩ hAB good_140) hc
  have hs₂ : rz (135/1000) ≤ 461894/1000000 := by
    have h := Real.sqrt_le_iff.mpr
      (show (0:ℝ) ≤ 6*(461894/1000000)-2 ∧ 1-3*(135/1000) ≤ (6*(461894/1000000)-2)^2 by norm_num)
    unfold rz
    linarith
  have hx₂ : x < 135/1000 := by
    by_contra! h
    exact (rational_red_bound h (by norm_num) hr₁.le (by norm_num) hs₂ hA red_num_2) hc
  by_contra! h
  exact (goodman_excludes hx.1 hx₂.le (by norm_num) ⟨by linarith, h⟩ hAB good_135) hc

#print axioms final_lower_bracket
end
end OSP.LeeNoel
