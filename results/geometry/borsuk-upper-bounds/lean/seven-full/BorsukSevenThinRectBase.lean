import BorsukSevenThinRectNumbers
import BorsukSevenSmallWeightCutoffs
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowU rim_monotone)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 800000
theorem rect_base_terms (b : Fin 14) (i : Fin 4) (j : Fin 5)
    {r S B v u : ℝ}
    (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hv0 : 0≤v) (hv1 : v≤rowU b) (hS0 : 0<S)
    (hS : 405/1000-v^2≤S^2) (hB0 : 0≤B) (hB : B^2=r^2-(1/(2*r)-r)^2)
    (hu0 : u≤(17/200)*B+1/(200000*S)) :
    u≤(17/200)*(thinB0 b:ℝ)+1/(200000*(thinS0 b:ℝ)) ∧
      v/(2*r*S)≤(rowU b:ℝ)/(2*(rowRLo b:ℝ)*(thinS0 b:ℝ)) := by
  have hc := rect_numOK b i j
  unfold rectNumOK at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨hl,hs,hB',_,_,_,hs2,hB2,_⟩ := hc
  have hl' : (0:ℝ)<rowRLo b := by exact_mod_cast hl
  have hs' : (0:ℝ)<thinS0 b := by exact_mod_cast hs
  have hB'' : (0:ℝ)≤thinB0 b := by exact_mod_cast hB'
  have hs2' : (thinS0 b:ℝ)^2≤405/1000-(rowU b:ℝ)^2 := by
    have H := (Rat.cast_le (K:=ℝ)).2 hs2
    push_cast at H
    exact H
  have hB2' : (rowRHi b:ℝ)^2-(1/(2*(rowRHi b:ℝ))-(rowRHi b:ℝ))^2≤(thinB0 b:ℝ)^2 := by exact_mod_cast hB2
  have hr := hl'.trans_le hrL
  have hv2 := (sq_le_sq₀ hv0 (hv0.trans hv1)).2 hv1
  have hss : (thinS0 b:ℝ)≤S := (sq_le_sq₀ hs'.le hS0.le).mp
    (by linarith only [hs2',hv2,hS])
  have hBB : B≤(thinB0 b:ℝ) := (sq_le_sq₀ hB0 hB'').mp
    (by rw [hB]; exact (rim_monotone hr hrH).trans hB2')
  constructor
  · exact hu0.trans (add_le_add (mul_le_mul_of_nonneg_left hBB (by norm_num))
      (one_div_le_one_div_of_le (by positivity) (by linarith only [hss])))
  · have hD : 2*(rowRLo b:ℝ)*(thinS0 b:ℝ)≤2*r*S := by
      have hh := mul_le_mul hrL hss hs'.le hr.le
      linarith only [hh]
    exact (div_le_div_of_nonneg_left hv0 (by positivity) hD).trans
      (div_le_div_of_nonneg_right hv1 (by positivity))

#print axioms rect_base_terms
end OSP.Borsuk.ThinCertificate
