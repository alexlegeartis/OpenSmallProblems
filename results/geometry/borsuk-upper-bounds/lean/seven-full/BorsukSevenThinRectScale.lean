import BorsukSevenThinRectNumbers
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowU)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 800000

theorem rect_actual_scale (b : Fin 14) (i : Fin 4) (j : Fin 5)
    {r h t R u a : ℝ}
    (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hR : 0<R) (h0 : 0≤h) (hRs : R^2+h^2=r^2)
    (hc : (rectAt b i j).covers h t)
    (hu : u≤(17/200)*(thinB0 b:ℝ)+1/(200000*(thinS0 b:ℝ)))
    (ha : a≤(rowU b:ℝ)/(2*(rowRLo b:ℝ)*(thinS0 b:ℝ))) :
    let q := (rectAt b i j).gate
    let e := h/(2*r*R)
    1-2*R^2≤(q.ell:ℝ) ∧ max 0 (u+e*t)≤(q.U:ℝ) ∧
      a-e*t≤(q.A:ℝ) ∧ (q.target:ℝ)≤1-t^2 := by
  let p := rectAt b i j
  let m := heightIndex b i
  have hck := rect_numOK b i j
  change rectNumOK b i j = true at hck
  unfold rectNumOK at hck
  simp only [decide_eq_true_eq] at hck
  obtain ⟨hlo,hs,hB,hR0,heL,heH,hs2,hB2,hR2,heL2,heH2,hE,hU0,hU,hA,hT⟩ := hck
  have hlo' : (0:ℝ)<rowRLo b := by exact_mod_cast hlo
  have hp := hlo'.trans_le hrL
  have hhH : h≤(p.hHi:ℝ) := hc.2.1
  have hhL : (p.hLo:ℝ)≤h := hc.1
  have hr2 := (sq_le_sq₀ hlo'.le hp.le).2 hrL
  have hH2 := (sq_le_sq₀ hp.le (hp.le.trans hrH)).2 hrH
  have hh2 := (sq_le_sq₀ h0 (h0.trans hhH)).2 hhH
  have rr0 : (0:ℝ)<thinR0 m := by exact_mod_cast hR0
  have rr2 : (thinR0 m:ℝ)^2≤(rowRLo b:ℝ)^2-(p.hHi:ℝ)^2 := by exact_mod_cast hR2
  have rlo : (thinR0 m:ℝ)≤R := (sq_le_sq₀ rr0.le hR.le).mp
    (by linarith only [rr2,hr2,hh2,hRs])
  have rhi : R≤r := (sq_le_sq₀ hR.le hp.le).mp
    (by linarith only [hRs,sq_nonneg h])
  have eL0 : (0:ℝ)≤thinELo m := by exact_mod_cast heL
  have eH0 : (0:ℝ)≤thinEHi m := by exact_mod_cast heH
  have eL2 : (thinELo m:ℝ)*(2*(rowRHi b:ℝ)^2)≤(p.hLo:ℝ) := by exact_mod_cast heL2
  have eH2 : (p.hHi:ℝ)≤(thinEHi m:ℝ)*(2*(rowRLo b:ℝ)*(thinR0 m:ℝ)) := by exact_mod_cast heH2
  have el : (thinELo m:ℝ)≤h/(2*r*R) := by
    apply (le_div_iff₀ (by positivity : 0<2*r*R)).2
    have wr := mul_le_mul_of_nonneg_left rhi hp.le
    have w := mul_le_mul_of_nonneg_left
      (show 2*r*R≤2*(rowRHi b:ℝ)^2 by nlinarith only [wr,hH2]) eL0
    exact w.trans (eL2.trans hhL)
  have eh : h/(2*r*R)≤(thinEHi m:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0<2*r*R)).2
    have wr := mul_le_mul hrL rlo rr0.le hp.le
    have w := mul_le_mul_of_nonneg_left
      (show 2*(rowRLo b:ℝ)*(thinR0 m:ℝ)≤2*r*R by linarith only [wr]) eH0
    exact hhH.trans (eH2.trans w)
  have hU0' : (0:ℝ)≤p.gate.U := by exact_mod_cast hU0
  have hU' : (17/200)*(thinB0 b:ℝ)+1/(200000*(thinS0 b:ℝ))+
      (thinELo m:ℝ)*min 0 (p.tHi:ℝ)+(thinEHi m:ℝ)*max 0 (p.tHi:ℝ)≤(p.gate.U:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).2 hU
    push_cast at H
    exact H
  have hA' : (rowU b:ℝ)/(2*(rowRLo b:ℝ)*(thinS0 b:ℝ))-
      (thinEHi m:ℝ)*min 0 (p.tLo:ℝ)-(thinELo m:ℝ)*max 0 (p.tLo:ℝ)≤(p.gate.A:ℝ) := by
    exact_mod_cast hA
  have hE' : 1-2*(rowRLo b:ℝ)^2+2*(p.hHi:ℝ)^2≤(p.gate.ell:ℝ) := by exact_mod_cast hE
  have hT' : (p.gate.target:ℝ)≤1-max ((p.tLo:ℝ)^2) ((p.tHi:ℝ)^2) := by exact_mod_cast hT
  obtain ⟨q1,q2,q3,q4⟩ := thin_rect_transfer hc eL0 el eh hu ha hU0' hU' hA'
    (show 1-2*r^2+2*(p.hHi:ℝ)^2≤(p.gate.ell:ℝ) by linarith only [hE',hr2]) hT' h0
  exact ⟨by linarith only [q1,hRs],q2,q3,q4⟩

#print axioms rect_actual_scale
end OSP.Borsuk.ThinCertificate
