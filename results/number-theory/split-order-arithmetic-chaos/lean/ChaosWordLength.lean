import ChaosModular
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace OSP.Chaos
open Real
open scoped Matrix
noncomputable section

theorem cf_cons (d : ℕ) (w : List ℕ) : cfWord (d::w) = cfStep d * cfWord w := by
  simp [cfWord]

theorem cf_word_nonneg (w : List ℕ) : ∀ i j, 0 ≤ cfWord w i j := by
  induction w with
  | nil =>
    intro i j
    change 0 ≤ (1 : IntMat) i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  | cons d w ih =>
    intro i j
    rw [cf_cons,Matrix.mul_apply,Fin.sum_univ_two]
    have h₀ : ∀ i j : Fin 2, 0≤cfStep d i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [cfStep]
    exact add_nonneg (mul_nonneg (h₀ i 0) (ih 0 j)) (mul_nonneg (h₀ i 1) (ih 1 j))

theorem cf_two_growth (a b : ℕ) (w : List ℕ) (ha : 0<a) (hb : 0<b) :
    2 * cfWord w 0 0 ≤ cfWord (a::b::w) 0 0 := by
  rw [cf_cons,cf_cons,← mul_assoc,Matrix.mul_apply,Fin.sum_univ_two]
  have he : (2:ℤ) ≤ (a:ℤ)*b+1 := by
    have hA : (1:ℤ)≤a := by exact_mod_cast ha
    have hB : (1:ℤ)≤b := by exact_mod_cast hb
    nlinarith
  change 2 * cfWord w 0 0 ≤ ((cfStep a * cfStep b) 0 0)*cfWord w 0 0+
    ((cfStep a * cfStep b) 0 1)*cfWord w 1 0
  simp only [Matrix.mul_apply,Fin.sum_univ_two,cfStep]
  change 2 * cfWord w 0 0 ≤ ((a:ℤ)*b+1*1)*cfWord w 0 0+
      ((a:ℤ)*1+1*0)*cfWord w 1 0
  simp only [mul_one,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_right he (cf_word_nonneg w 0 0)).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (cf_word_nonneg w 1 0)))

theorem cf_word_growth (w : List ℕ) (hw : ∀ d∈w, 0<d) :
    (2:ℤ)^(w.length/2) ≤ cfWord w 0 0 := by
  cases w with
  | nil => simp [cfWord]
  | cons a t =>
    cases t with
    | nil =>
      have h := hw a (by simp)
      rw [cf_cons]
      change (2:ℤ)^(1/2) ≤ (cfStep a * 1) 0 0
      rw [mul_one]
      change (1:ℤ)≤(a:ℤ)
      exact_mod_cast h
    | cons b w =>
      have ha := hw a (by simp)
      have hb := hw b (by simp)
      have hw' : ∀ d∈w, 0<d := fun d hd => hw d (by simp [hd])
      have hh := cf_word_growth w hw'
      have hs : (a::b::w).length/2 = w.length/2+1 := by simp; omega
      rw [hs,pow_succ']
      exact (mul_le_mul_of_nonneg_left hh (by decide)).trans (cf_two_growth a b w ha hb)
termination_by w.length

theorem cf_word_det (w : List ℕ) : (cfWord w).det=(-1:ℤ)^w.length := by
  induction w with
  | nil => simp [cfWord]
  | cons d w ih =>
    rw [cf_cons,Matrix.det_mul,ih,List.length_cons,pow_succ']
    have h : (cfStep d).det=-1 := by simp [cfStep,Matrix.det_fin_two]
    rw [h]

theorem cf_numerator_dvd {w : List ℕ} {c a : ℕ}
    (h : cfWord w 1 0*(c:ℤ)=cfWord w 0 0*(a:ℤ)) :
    cfWord w 0 0 ∣ (c:ℤ) := by
  let A := cfWord w
  have hd : A.det^2=1 := by
    unfold A
    rw [cf_word_det, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hEq : (c:ℤ)*A.det=A 0 0*((c:ℤ)*A 1 1-A 0 1*(a:ℤ)) := by
    rw [Matrix.det_fin_two]
    change A 1 0 * (c:ℤ) = A 0 0 * (a:ℤ) at h
    linear_combination -(A 0 1)*h
  refine ⟨((c:ℤ)*A 1 1-A 0 1*(a:ℤ))*A.det,?_⟩
  linear_combination (c:ℤ)*(-hd)+A.det*hEq

theorem cf_length_bound (w : List ℕ) {c a : ℕ} (hc : 1<c)
    (h : cfWord w 1 0*(c:ℤ)=cfWord w 0 0*(a:ℤ)) (hw : ∀ d∈w, 0<d) :
    (w.length:ℝ) ≤ 2*log (c:ℝ)/log 2 + 1 := by
  have hG := cf_word_growth w hw
  have hp : 0<cfWord w 0 0 := (by positivity : 0 < (2:ℤ)^(w.length/2)).trans_le hG
  have hpos : (0:ℤ)<c := by positivity
  have hle := Int.le_of_dvd hpos (cf_numerator_dvd h)
  have hR : (2:ℝ)^(w.length/2) ≤ (c:ℝ) := by exact_mod_cast hG.trans hle
  have hl : (0:ℝ)<log 2 := log_pos (by norm_num)
  have hx := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(w.length/2)) hR
  rw [log_pow] at hx
  have hy : ((w.length/2:ℕ):ℝ) ≤ log (c:ℝ)/log 2 :=
    (le_div_iff₀ hl).mpr (by linarith)
  have hz : (w.length:ℝ) ≤ 2*((w.length/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show w.length≤2*(w.length/2)+1 by omega)
  rw [show (2:ℝ)*log (c:ℝ)/log 2 = 2*(log (c:ℝ)/log 2) by ring]
  linarith

theorem cf_period_log_bound (w v : List ℕ) {c a : ℕ} (hc : 1<c)
    (h : cfWord w 1 0*(c:ℤ)=cfWord w 0 0*(a:ℤ)) (hw : ∀ d∈w, 0<d)
    (hv : v.length≤2*w.length+4) :
    (v.length:ℝ) ≤ (10/log 2)*log (c:ℝ) := by
  have hl : (0:ℝ)<log 2 := log_pos (by norm_num)
  have hC : (2:ℝ)≤c := by exact_mod_cast hc
  have hL := log_le_log (by norm_num : (0:ℝ)<2) hC
  have hL' : (1:ℝ) ≤ log (c:ℝ)/log 2 := (le_div_iff₀ hl).mpr (by simpa using hL)
  have hv' : (v.length:ℝ) ≤ 2*(w.length:ℝ)+4 := by exact_mod_cast hv
  rw [show (10:ℝ)/log 2*log (c:ℝ) = 10*(log (c:ℝ)/log 2) by ring]
  have hh := cf_length_bound w hc h hw
  rw [show (2:ℝ)*log (c:ℝ)/log 2 = 2*(log (c:ℝ)/log 2) by ring] at hh
  linarith

#print axioms cf_period_log_bound
end
end OSP.Chaos
