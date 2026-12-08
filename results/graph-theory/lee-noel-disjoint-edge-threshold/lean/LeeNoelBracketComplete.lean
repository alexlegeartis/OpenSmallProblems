import LeeNoelBracket
namespace OSP.LeeNoel
noncomputable section
open Set

theorem good_13 : 2*avg (5/3) (1/3) < 2+6*(1/3:ℝ)^2 := by
  have hp : P (1/3)^(-(5/3):ℝ) < 2/3 := by
    apply rpow_lt_of_log (by norm_num) (by norm_num [P])
    let a : ℝ := 2/3
    let b : ℝ := P (1/3)
    let r : ℝ := -(5/3)
    change r*Real.log b < Real.log a
    have ha := (log_interval (z := a) (by norm_num [a])).1
    have hb := (log_interval (z := b) (by norm_num [b,P])).1
    have hc : r*(logMid b-logError b) < logMid a-logError a := by
      norm_num [a,b,r,P,logMid,logError,logPoint,Finset.sum_range_succ]
    exact ((mul_le_mul_of_nonpos_left hb (by norm_num [r])).trans_lt hc).trans_le ha
  have hq : Q (1/3)^(-(5/3):ℝ) < 2 := by
    apply rpow_lt_of_log (by norm_num) (by norm_num [Q])
    let a : ℝ := 2
    let b : ℝ := Q (1/3)
    let r : ℝ := -(5/3)
    change r*Real.log b < Real.log a
    have ha := (log_interval (z := a) (by norm_num [a])).1
    have hb := (log_interval (z := b) (by norm_num [b,Q])).1
    have hc : r*(logMid b-logError b) < logMid a-logError a := by
      norm_num [a,b,r,Q,logMid,logError,logPoint,Finset.sum_range_succ]
    exact ((mul_le_mul_of_nonpos_left hb (by norm_num [r])).trans_lt hc).trans_le ha
  unfold avg
  linarith

theorem final_lower_bracket_no_input {x A B r : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/3))
    (hr : 0 ≤ r) (hAB : 2+6*x^2 ≤ A+B) (hA : triLower (rz x) ≤ A)
    (hc : weak x A B r) : 1964/1000 < r := by
  have h : 5/3 ≤ r := by
    by_contra! hh
    exact (goodman_excludes hx.1 hx.2 (by norm_num) ⟨hr,hh.le⟩ hAB good_13) hc
  exact final_lower_bracket hx h hAB hA hc
#print axioms final_lower_bracket_no_input
end
end OSP.LeeNoel
