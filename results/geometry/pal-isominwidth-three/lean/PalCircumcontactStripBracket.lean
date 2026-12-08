import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OSP.PalCircumcontact
noncomputable section

def stripBracket (E a δ : ℝ) :=
  Real.sqrt (1+a-E/2-δ)-(a/2+δ)/Real.sqrt (1+a-E/2-δ)

theorem stripBracket_lower (E a δ : ℝ) (hE : E∈Set.Icc (0:ℝ) (39/100)) (ha : a∈Set.Icc (0:ℝ) E)
    (hδ : δ∈Set.Icc (0:ℝ) ((E-a)^2/(4*(1-E)))) :
    (197/250 : ℝ) < stripBracket E a δ := by
  let δ' : ℝ := 624/10000
  have hEa := hE.1
  have hEb := hE.2
  have ha0 := ha.1
  have ha1 := ha.2
  have hδ0 := hδ.1
  have h1 : δ≤δ' := by
    apply hδ.2.trans
    apply (div_le_iff₀ (by have := hE.2; linarith : (0:ℝ)<4*(1-E))).2
    have hb : (E-a)^2≤(39/100:ℝ)^2 :=
      (sq_le_sq₀ (by have := ha.2; linarith) (by norm_num)).2 (by have := hE.2; have := ha.1; linarith)
    dsimp [δ']
    nlinarith only [hb,hEb]
  let x := Real.sqrt (1-E/2-δ')
  let y := Real.sqrt (1+a-E/2-δ')
  have hx0 : 0≤x := Real.sqrt_nonneg _
  have hy0 : 0≤y := Real.sqrt_nonneg _
  have hx2 : x^2=1-E/2-δ' := Real.sq_sqrt (by dsimp [δ']; have := hE.2; linarith)
  have hxy : x≤y := Real.sqrt_le_sqrt (by have := ha.1; linarith)
  have hy2 : y^2=1+a-E/2-δ' := Real.sq_sqrt (by dsimp [δ']; have := hE.2; have := ha.1; linarith)
  have hx : (8617/10000:ℝ)≤x := by
    apply (sq_le_sq₀ (by norm_num) hx0).1
    rw [hx2]
    dsimp [δ']
    linarith only [hEb]
  have hxp : 0<x := (by norm_num : (0:ℝ)<8617/10000).trans_le hx
  have hyp : 0<y := hxp.trans_le hxy
  have ha': y-(a/2+δ')/y ≥ x-δ'/x := by
    have hA : a=y^2-x^2 := by linarith only [hx2,hy2]
    rw [hA]
    apply (le_of_mul_le_mul_right ?_ (show 0<x*y by positivity))
    field_simp
    have ht : 0≤x*(y-x)+2*δ' := by dsimp [δ']; positivity [sub_nonneg.mpr hxy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) ht]
  have hb : (197/250:ℝ)<x-δ'/x := by
    have h : δ'/x≤δ'/(8617/10000) :=
      div_le_div_of_nonneg_left (by dsimp [δ']; norm_num) (by norm_num) hx
    dsimp [δ'] at h
    norm_num at h
    linarith only [h,hx]
  have hd0 : δ≤(624/10000:ℝ) := h1
  have hyy : y≤Real.sqrt (1+a-E/2-δ) := Real.sqrt_le_sqrt (by dsimp [δ']; linarith only [hd0])
  have hu : (a/2+δ)/Real.sqrt (1+a-E/2-δ)≤(a/2+δ')/y := by
    have hn : 0≤a/2+δ := by have := ha.1; have := hδ.1; positivity
    exact (div_le_div_of_nonneg_left hn hyp hyy).trans (div_le_div_of_nonneg_right (by dsimp [δ']; linarith only [hd0]) hyp.le)
  unfold stripBracket
  exact hb.trans_le (ha'.trans (sub_le_sub hyy hu))

theorem strip_halfdistance (E a δ h v d : ℝ) (hE : E∈Set.Icc (0:ℝ) (39/100)) (ha : a∈Set.Icc (0:ℝ) E)
    (hδ : δ∈Set.Icc (0:ℝ) ((E-a)^2/(4*(1-E))))
    (hh : 1+a-E/2-δ≤h) (hv : h*|v|≤a/2+δ) (hD : (23/20:ℝ)<d) :
    (8/25:ℝ)<(d/Real.sqrt 8)*Real.sqrt h*(1-|v|) := by
  let m := 1+a-E/2-δ
  have hδ' : δ≤(624/10000:ℝ) := by
    apply hδ.2.trans
    apply (div_le_iff₀ (by have := hE.2; linarith : (0:ℝ)<4*(1-E))).2
    have hb : (E-a)^2≤(39/100:ℝ)^2 :=
      (sq_le_sq₀ (by have := ha.2; linarith) (by norm_num)).2
        (by have := hE.2; have := ha.1; linarith)
    nlinarith only [hb,hE.2]
  have hm : 0<m := by dsimp [m]; linarith only [hE.2,ha.1,hδ']
  have hh0 : 0<h := hm.trans_le hh
  have hs : 0<Real.sqrt h := Real.sqrt_pos.mpr hh0
  have hmS : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  have hS : Real.sqrt m≤Real.sqrt h := Real.sqrt_le_sqrt hh
  have hδ0 : 0≤a/2+δ := by have := ha.1; have := hδ.1; positivity
  have hT1 : h*|v|/Real.sqrt h≤(a/2+δ)/Real.sqrt m :=
    (div_le_div_of_nonneg_right hv hs.le).trans (div_le_div_of_nonneg_left hδ0 hmS hS)
  have hT2 : Real.sqrt h*(1-|v|)=Real.sqrt h-h*|v|/Real.sqrt h := by
    have hh := (Real.sq_sqrt hh0.le)
    field_simp
    nlinarith only [congrArg (fun z=>z*|v|) hh]
  have hB := stripBracket_lower E a δ hE ha hδ
  have hR : (197/250:ℝ) < Real.sqrt h*(1-|v|) :=
    hB.trans_le (by rw [hT2]; exact sub_le_sub hS hT1)
  have hpos : 0<Real.sqrt 8 := by positivity
  have hL : (23/20)/Real.sqrt 8<d/Real.sqrt 8 := (div_lt_div_iff_of_pos_right hpos).2 hD
  have hs8 : Real.sqrt (8:ℝ)≤283/100 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hpL : (23/20)/(283/100:ℝ)≤d/Real.sqrt 8 :=
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤23/20) hpos hs8).trans hL.le
  have hdp : 0<d := by linarith
  have HH := mul_lt_mul_of_pos_left hR (show 0<d/Real.sqrt 8 by positivity)
  have H := (mul_le_mul_of_nonneg_right hpL (show 0≤(197/250:ℝ) by norm_num)).trans_lt HH
  norm_num at H
  have HH' : (8/25:ℝ)<4531/14150 := by norm_num
  simpa only [mul_assoc] using HH'.trans H

#print axioms strip_halfdistance
#print axioms stripBracket_lower
end
end OSP.PalCircumcontact
