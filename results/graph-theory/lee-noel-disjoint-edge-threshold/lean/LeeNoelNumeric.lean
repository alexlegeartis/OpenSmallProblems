import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import LeeNoelScale
namespace OSP.LeeNoel
noncomputable section
open Set
open Finset

def logPoint (z : ℝ) : ℝ := (z-1)/(z+1)
def logMid (z : ℝ) : ℝ := 2*∑ i ∈ range 6, (logPoint z)^(2*i+1)/(2*i+1:ℕ)
def logError (z : ℝ) : ℝ := 2*(|logPoint z|^13/(1-(logPoint z)^2))

theorem log_interval {z : ℝ} (hz : 0 < z) :
    logMid z-logError z ≤ Real.log z ∧ Real.log z ≤ logMid z+logError z := by
  have hp : |logPoint z| < 1 := by
    unfold logPoint
    rw [abs_div, abs_of_pos (by positivity : 0 < z+1), div_lt_one₀ (by positivity)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have h := Real.sum_range_sub_log_div_le hp 6
  have ha : (1+logPoint z)/(1-logPoint z) = z := by
    unfold logPoint
    field_simp
    <;> ring
  rw [ha] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold logMid logError
  push_cast
  change -( |logPoint z| ^ (2*6+1) / (1-logPoint z^2)) ≤ _ at hl
  change _ ≤ |logPoint z| ^ (2*6+1) / (1-logPoint z^2) at hu
  norm_num at hl hu
  constructor <;> linarith only [hl,hu]

theorem lt_rpow_of_log {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a < r*Real.log b) : a < b^r := by
  apply (Real.log_lt_log_iff ha (Real.rpow_pos_of_pos hb _)).1
  rw [Real.log_rpow hb]; simpa only [mul_comm] using h

theorem rpow_lt_of_log {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : r*Real.log b < Real.log a) : b^r < a := by
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hb _) ha).1
  rw [Real.log_rpow hb]; simpa only [mul_comm] using h

theorem mul_rpow_lt_one_of_log {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a+r*Real.log b < 0) : a*b^r < 1 := by
  apply (Real.log_lt_log_iff (mul_pos ha (Real.rpow_pos_of_pos hb _)) zero_lt_one).1
  rwa [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hb _).ne', Real.log_rpow hb, Real.log_one]

theorem one_lt_mul_rpow_of_log {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < Real.log a+r*Real.log b) : 1 < a*b^r := by
  apply (Real.log_lt_log_iff zero_lt_one (mul_pos ha (Real.rpow_pos_of_pos hb _))).1
  rwa [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hb _).ne', Real.log_rpow hb, Real.log_one]

def upperX : ℝ := 132787/1000000
def upperA : ℝ := 6*upperX*(1-upperX^2)
def upperB : ℝ := 2+6*upperX^2-upperA
def upperRate : ℝ := 19653/10000

theorem upper_exact : strict upperX upperA upperB upperRate := by
  unfold strict red blue
  constructor
  · refine mul_rpow_lt_one_of_log (by norm_num [upperA,upperX]) (by norm_num [P,upperX]) ?_
    have ha := (log_interval (z := upperA) (by norm_num [upperA,upperX])).2
    have hP := (log_interval (z := P upperX) (by norm_num [P,upperX])).2
    have hh : logMid upperA+logError upperA+
        upperRate*(logMid (P upperX)+logError (P upperX)) < 0 := by
      norm_num [logMid,logError,logPoint,Finset.sum_range_succ,upperA,upperX,P,upperRate]
    exact ((add_le_add ha (mul_le_mul_of_nonneg_left hP (by norm_num [upperRate])))).trans_lt hh
  · refine mul_rpow_lt_one_of_log (by norm_num [upperB,upperA,upperX]) (by norm_num [Q,upperX]) ?_
    have hb := (log_interval (z := upperB) (by norm_num [upperB,upperA,upperX])).2
    have hQ := (log_interval (z := Q upperX) (by norm_num [Q,upperX])).2
    have hh : logMid upperB+logError upperB+
        upperRate*(logMid (Q upperX)+logError (Q upperX)) < 0 := by
      norm_num [logMid,logError,logPoint,Finset.sum_range_succ,upperB,upperA,upperX,Q,upperRate]
    exact ((add_le_add hb (mul_le_mul_of_nonneg_left hQ (by norm_num [upperRate])))).trans_lt hh


theorem num_1 : (114/100:ℝ)^(-1961/1000:ℝ) < (7734097/10000000:ℝ) := by
  apply rpow_lt_of_log (by norm_num) (by norm_num)
  let a : ℝ := 7734097/10000000
  let b : ℝ := 114/100
  let r : ℝ := -1961/1000
  change r*Real.log b < Real.log a
  have ha := (log_interval (z := a) (by norm_num [a])).1
  have hb := (log_interval (z := b) (by norm_num [b])).1
  have hc : r*(logMid b-logError b) < logMid a-logError a := by
    norm_num [a,b,r,logMid,logError,logPoint,Finset.sum_range_succ]
  exact ((mul_le_mul_of_nonpos_left hb (by norm_num [r])).trans_lt hc).trans_le ha

theorem num_2 : (86/100:ℝ)^(-1961/1000:ℝ) < (13441525/10000000:ℝ) := by
  apply rpow_lt_of_log (by norm_num) (by norm_num)
  let a : ℝ := 13441525/10000000
  let b : ℝ := 86/100
  let r : ℝ := -1961/1000
  change r*Real.log b < Real.log a
  have ha := (log_interval (z := a) (by norm_num [a])).1
  have hb := (log_interval (z := b) (by norm_num [b])).1
  have hc : r*(logMid b-logError b) < logMid a-logError a := by
    norm_num [a,b,r,logMid,logError,logPoint,Finset.sum_range_succ]
  exact ((mul_le_mul_of_nonpos_left hb (by norm_num [r])).trans_lt hc).trans_le ha

theorem num_3 : (1135/1000:ℝ)^(-1964/1000:ℝ) < (7798089/10000000:ℝ) := by
  apply rpow_lt_of_log (by norm_num) (by norm_num)
  let a : ℝ := 7798089/10000000
  let b : ℝ := 1135/1000
  let r : ℝ := -1964/1000
  change r*Real.log b < Real.log a
  have ha := (log_interval (z := a) (by norm_num [a])).1
  have hb := (log_interval (z := b) (by norm_num [b])).1
  have hc : r*(logMid b-logError b) < logMid a-logError a := by
    norm_num [a,b,r,logMid,logError,logPoint,Finset.sum_range_succ]
  exact ((mul_le_mul_of_nonpos_left hb (by norm_num [r])).trans_lt hc).trans_le ha

theorem num_4 : (865/1000:ℝ)^(-1964/1000:ℝ) < (13295369/10000000:ℝ) := by
  apply rpow_lt_of_log (by norm_num) (by norm_num)
  let a : ℝ := 13295369/10000000
  let b : ℝ := 865/1000
  let r : ℝ := -1964/1000
  change r*Real.log b < Real.log a
  have ha := (log_interval (z := a) (by norm_num [a])).1
  have hb := (log_interval (z := b) (by norm_num [b])).1
  have hc : r*(logMid b-logError b) < logMid a-logError a := by
    norm_num [a,b,r,logMid,logError,logPoint,Finset.sum_range_succ]
  exact ((mul_le_mul_of_nonpos_left hb (by norm_num [r])).trans_lt hc).trans_le ha

theorem good_140 : 2*avg (1961/1000) (14/100) < 2+6*(14/100:ℝ)^2 := by
  unfold avg P Q
  have h1 : ((1+14/100):ℝ)^(-(1961/1000):ℝ) < 7734097/10000000 := by convert! num_1 using 2 <;> norm_num
  have h2 : ((1-14/100):ℝ)^(-(1961/1000):ℝ) < 13441525/10000000 := by convert! num_2 using 2 <;> norm_num
  linarith
theorem good_135 : 2*avg (1964/1000) (135/1000) < 2+6*(135/1000:ℝ)^2 := by
  unfold avg P Q
  have h1 : ((1+135/1000):ℝ)^(-(1964/1000):ℝ) < 7798089/10000000 := by convert! num_3 using 2 <;> norm_num
  have h2 : ((1-135/1000):ℝ)^(-(1964/1000):ℝ) < 13295369/10000000 := by convert! num_4 using 2 <;> norm_num
  linarith

theorem red_num_1 : 1 < 48*(460263/1000000:ℝ)^2*(1-2*(460263/1000000:ℝ)) * P (14/100:ℝ)^(5/3:ℝ) := by
  let a : ℝ := 48*(460263/1000000:ℝ)^2*(1-2*(460263/1000000:ℝ))
  let b : ℝ := P (14/100:ℝ)
  let r : ℝ := 5/3
  change 1 < a*b^r
  apply one_lt_mul_rpow_of_log (by norm_num [a]) (by norm_num [b,P])
  have ha := (log_interval (z := a) (by norm_num [a])).1
  have hb := (log_interval (z := b) (by norm_num [b,P])).1
  have hc : 0 < (logMid a-logError a)+r*(logMid b-logError b) := by
    norm_num [a,b,r,P,logMid,logError,logPoint,Finset.sum_range_succ]
  exact hc.trans_le (add_le_add ha (mul_le_mul_of_nonneg_left hb (by norm_num [r])))

theorem red_num_2 : 1 < 48*(461894/1000000:ℝ)^2*(1-2*(461894/1000000:ℝ)) * P (135/1000:ℝ)^(1961/1000:ℝ) := by
  let a : ℝ := 48*(461894/1000000:ℝ)^2*(1-2*(461894/1000000:ℝ))
  let b : ℝ := P (135/1000:ℝ)
  let r : ℝ := 1961/1000
  change 1 < a*b^r
  apply one_lt_mul_rpow_of_log (by norm_num [a]) (by norm_num [b,P])
  have ha := (log_interval (z := a) (by norm_num [a])).1
  have hb := (log_interval (z := b) (by norm_num [b,P])).1
  have hc : 0 < (logMid a-logError a)+r*(logMid b-logError b) := by
    norm_num [a,b,r,P,logMid,logError,logPoint,Finset.sum_range_succ]
  exact hc.trans_le (add_le_add ha (mul_le_mul_of_nonneg_left hb (by norm_num [r])))

#print axioms good_140
#print axioms good_135
#print axioms red_num_1
#print axioms red_num_2
#print axioms upper_exact
end
end OSP.LeeNoel
