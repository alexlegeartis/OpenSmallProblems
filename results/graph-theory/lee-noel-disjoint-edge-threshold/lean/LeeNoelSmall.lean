import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace OSP.LeeNoel
noncomputable section
open Set

def P (x : ℝ) := 1+x
def Q (x : ℝ) := 1-x

def avg (r x : ℝ) := (P x^(-r) + Q x^(-r))/2
def diff (r x : ℝ) := (Q x^(-r) - P x^(-r))/2

theorem P_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < P x := by
  unfold P
  linarith [hx.1]

theorem Q_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < Q x := by
  unfold Q
  linarith [hx.2]

theorem avg_zero (r : ℝ) : avg r 0 = 1 := by simp [avg, P, Q]
theorem diff_zero (r : ℝ) : diff r 0 = 0 := by simp [diff, P, Q]

theorem hasDerivAt_avg (r : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (avg r) (r * diff (r+1) x) x := by
  have hP : HasDerivAt P 1 x := by simpa [P] using! (hasDerivAt_id x).const_add 1
  have hQ : HasDerivAt Q (-1) x := by simpa [Q] using! (hasDerivAt_id x).const_sub 1
  convert! ((hP.rpow_const (p := -r) (Or.inl (P_pos hx).ne')).add
    (hQ.rpow_const (p := -r) (Or.inl (Q_pos hx).ne'))).div_const 2 using 1
  unfold diff
  rw [show -r-1 = -(r+1) by ring]
  ring

theorem hasDerivAt_diff (r : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (diff r) (r * avg (r+1) x) x := by
  have hP : HasDerivAt P 1 x := by simpa [P] using! (hasDerivAt_id x).const_add 1
  have hQ : HasDerivAt Q (-1) x := by simpa [Q] using! (hasDerivAt_id x).const_sub 1
  convert! ((hQ.rpow_const (p := -r) (Or.inl (Q_pos hx).ne')).sub
    (hP.rpow_const (p := -r) (Or.inl (P_pos hx).ne'))).div_const 2 using 1
  unfold avg
  rw [show -r-1 = -(r+1) by ring]
  ring

theorem diff_nonneg {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ diff r x := by
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have h : P x^(-r) ≤ Q x^(-r) :=
    Real.rpow_le_rpow_of_nonpos (Q_pos hx') (by unfold Q P; linarith [hx.1]) (by linarith)
  unfold diff
  linarith

theorem avg_mono_x {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (avg r) (Ico (0 : ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico (0:ℝ) 1) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_avg r ⟨by linarith [hx.1],hx.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (hasDerivAt_avg r ⟨by linarith [hx.1],hx.2⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_avg r ⟨by linarith [hx.1],hx.2⟩).deriv]
    exact mul_nonneg hr (diff_nonneg (by linarith) ⟨hx.1.le,hx.2⟩)

theorem avg_mono_exponent {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : avg a x ≤ avg b x := by
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  by_cases hb : b = 0
  · have : a = b := by linarith
    rw [this]
  let l := a/b
  have hbpos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
  have hl : 0 ≤ l := div_nonneg ha hbpos.le
  have hl' : l ≤ 1 := (div_le_one₀ hbpos).2 hab
  have hterm (c : ℝ) (hc : 0 < c) : c^(-a) ≤ (1-l)+l*c^(-b) := by
    have he :  (1-l) * (0:ℝ) + l * (Real.log c * -b) = Real.log c * -a := by
      dsimp [l]
      field_simp
      <;> ring
    have hg := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (Real.log c * -b))
      (sub_nonneg.mpr hl') hl (show 1-l+l = 1 by ring)
    simp only [smul_eq_mul, he, Real.exp_zero, mul_one] at hg
    simpa only [Real.rpow_def_of_pos hc] using hg
  have hP := hterm _ (P_pos hx')
  have hQ := hterm _ (Q_pos hx')
  have h1 : 1 ≤ avg b x := by
    rw [← avg_zero b]
    exact avg_mono_x hbpos.le (by simp) hx hx.1
  unfold avg at h1 ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr h1)]

theorem compareFromZero {f g f' g' : ℝ → ℝ} {c x : ℝ}
    (hx : x ∈ Icc 0 c) (h0 : f 0 ≤ g 0)
    (hf : ∀ z ∈ Icc 0 c, HasDerivAt f (f' z) z)
    (hg : ∀ z ∈ Icc 0 c, HasDerivAt g (g' z) z)
    (hd : ∀ z ∈ Icc 0 c, f' z ≤ g' z) : f x ≤ g x := by
  have hD (z : ℝ) (hz : z ∈ Icc 0 c) := (hg z hz).sub (hf z hz)
  have hm : MonotoneOn (fun z => g z - f z) (Icc 0 c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (hD z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hD z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      change 0 ≤ deriv (g-f) z
      rw [(hD z (interior_subset hz)).deriv]
      exact sub_nonneg.mpr (hd z (interior_subset hz))
  have hh := hm (show (0:ℝ) ∈ Icc 0 c from ⟨le_rfl,hx.1.trans hx.2⟩) hx hx.1
  linarith

private theorem small_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/10)) : x ∈ Ioo (-1:ℝ) 1 :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem avg_six_bound {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 6)
    (hx : x ∈ Icc (0:ℝ) (1/10)) : avg r x ≤ 5/4 := by
  have hxs : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,(small_mem hx).2⟩
  calc
    _ ≤ avg 6 x := avg_mono_exponent hxs hr hr'
    _ ≤ avg 6 (1/10) := avg_mono_x (by norm_num) hxs (by norm_num) hx.2
    _ ≤ _ := by unfold avg P Q; norm_num [show (-6:ℝ) = -(6:ℕ) by norm_num, Real.rpow_neg, Real.rpow_natCast]

private theorem diff_linear_bound {r x : ℝ} (hr : 0 ≤ r) (hr' : r+1 ≤ 6)
    (hx : x ∈ Icc (0:ℝ) (1/10)) : diff r x ≤ (r* (5/4)) * x := by
  apply compareFromZero hx (by simp [diff_zero])
    (fun z hz => hasDerivAt_diff r (small_mem hz))
    (fun z _ => by simpa using! (hasDerivAt_id z).const_mul (r*(5/4)))
  intro z hz
  exact mul_le_mul_of_nonneg_left (avg_six_bound (by linarith) hr' hz) hr

private theorem avg_quadratic_bound {r x : ℝ} (hr : 0 ≤ r) (hr' : r+2 ≤ 6)
    (hx : x ∈ Icc (0:ℝ) (1/10)) :
    avg r x ≤ 1+(r*(r+1)*(5/4)/2)*x^2 := by
  let c := r*(r+1)*(5/4)/2
  have hg (z : ℝ) : HasDerivAt (fun z => 1+c*z^2) (r*((r+1)*(5/4))*z) z := by
    have hh := (((hasDerivAt_id z).pow 2).const_mul c).const_add 1
    convert! hh using 1
    dsimp [c]
    ring
  apply compareFromZero hx (by simp [avg_zero])
      (fun z hz => hasDerivAt_avg r (small_mem hz)) (fun z _ => hg z)
  intro z hz
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  exact diff_linear_bound (by linarith) (by linarith) hz

private theorem diff_cubic_bound {r x : ℝ} (hr : 0 ≤ r) (hr' : r+3 ≤ 6)
    (hx : x ∈ Icc (0:ℝ) (1/10)) :
    diff r x ≤ r*x+(r*(r+1)*(r+2)*(5/4)/6)*x^3 := by
  let c := r*(r+1)*(r+2)*(5/4)/6
  have hg (z : ℝ) : HasDerivAt (fun z => r*z+c*z^3) (r*(1+((r+1)*(r+2)*(5/4)/2)*z^2)) z := by
    have hh := ((hasDerivAt_id z).const_mul r).add (((hasDerivAt_id z).pow 3).const_mul c)
    convert! hh using 1
    dsimp [c]
    ring
  apply compareFromZero hx (by simp [diff_zero])
      (fun z hz => hasDerivAt_diff r (small_mem hz)) (fun z _ => hg z)
  intro z hz
  apply mul_le_mul_of_nonneg_left _ hr
  convert! (avg_quadratic_bound (r := r+1) (by linarith) (by linarith) hz) using 1 <;> ring

theorem avg_small {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hx : x ∈ Icc (0:ℝ) (1/10)) :
    avg r x ≤ 1+(r*(r+1)/2)*x^2+(25/4)*x^4 := by
  have hr4 : r*(r+1)*(r+2)*(r+3)*(5/4)/24 ≤ (25:ℝ)/4 := by
    calc
      _ ≤ (2*3*4*5*(5/4)/24:ℝ) := by gcongr <;> linarith
      _ = _ := by norm_num
  let c := r*(r+1)*(r+2)*(r+3)*(5/4)/24
  have hg (z : ℝ) : HasDerivAt (fun z => 1+(r*(r+1)/2)*z^2+c*z^4)
      (r*((r+1)*z+((r+1)*(r+2)*(r+3)*(5/4)/6)*z^3)) z := by
    have hh := ((((hasDerivAt_id z).pow 2).const_mul (r*(r+1)/2)).add
      (((hasDerivAt_id z).pow 4).const_mul c)).const_add 1
    convert! hh using 1 <;> norm_num [c, id] <;> ring
  have h := compareFromZero hx (by simp [avg_zero])
      (fun z hz => hasDerivAt_avg r (small_mem hz)) (fun z _ => hg z) (fun z hz => by
        apply mul_le_mul_of_nonneg_left _ hr
        convert! (diff_cubic_bound (r := r+1) (by linarith) (by linarith) hz) using 1 <;> ring)
  exact h.trans (by gcongr)

#print axioms avg_small
#print axioms avg_mono_exponent
#print axioms avg_mono_x
end
end OSP.LeeNoel
