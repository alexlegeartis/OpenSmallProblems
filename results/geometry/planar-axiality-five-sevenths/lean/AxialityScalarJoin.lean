import AxialityMassPartition
import AxialityLiteralFinal

namespace OSP.Axiality

lemma parityK_eq_shapeK (S : ℝ) : 3*parityMu S/2-1=shapeK S := by
  unfold parityMu shapeK parityShape
  let c := max (2/(3-S)) (min (2*(2-S)/(4-S)) (2/(1+Real.sqrt (2-S))))
  change 3*max (2*(Real.sqrt 2-1)) c/2-1 =
    max (3*Real.sqrt 2-4) ((3/2)*c-1)
  by_cases h : 2*(Real.sqrt 2-1)≤c
  · rw [max_eq_right h,max_eq_right (by linarith : 3*Real.sqrt 2-4≤(3/2)*c-1)]
    ring
  · have ht := le_of_not_ge h
    rw [max_eq_left ht,max_eq_left (by linarith : (3/2)*c-1≤3*Real.sqrt 2-4)]
    ring

theorem scalar_all_cases {C : Caps} {S z : ℝ}
    (hS : 0≤S) (hS' : S≤1) (hz : 0≤z) (hz' : z≤1)
    (ha0 : 0≤C.a) (hb0 : 0≤C.b) (hc0 : 0≤C.c) (hd0 : 0≤C.d)
    (he0 : 0≤C.e) (hf0 : 0≤C.f)
    (hc : C.c≤C.d) (habd : C.a+C.b+C.d≤1/3) (hcef : C.c+C.e+C.f≤1/3)
    (hdef : C.d+C.e+C.f≤1/3)
    (hab : C.a+C.b≤(2-S)/6) (hde : C.d+C.e≤1/6) (ha : C.a≤(2-S)/6)
    (hd : 6*C.d≤Dbar S z) (he : 6*C.e≤z)
    (hH : horizontal C≤(5/7)*(1+total C))
    (hP₁ : parity₁ C (shapeK S)≤(5/7)*(1+total C))
    (hP₂ : parity₂ C (shapeK S)≤(5/7)*(1+total C))
    (hClip : 0<S → 0<z → (1-5/7)*(1+total C)≤C.a+C.d+C.e →
      ∀ beta : ℝ, quadOverlap S z (alpha S z) beta≤2*Wbar S z-(2-3*(5/7))*(1+total C)) :
    False := by
  let t := total C
  let V := (5/7)*(1+t)
  have ht : t≤2/3 := by dsimp [t,total]; linarith
  have h0 : 1≤V := by
    apply le_trans _ hH
    unfold horizontal
    linarith [le_min ha0 hf0,le_min hb0 he0,le_min hc0 hd0]
  obtain ⟨hfa,hbe⟩ := beta_case_closed C (shapeK S) V ht hc habd hdef (shape_base S)
    h0 hH hP₂ le_rfl
  have hh : 1+C.f+C.b+C.c≤V := by
    unfold horizontal at hH
    rw [min_eq_right hfa.le,min_eq_left hbe.le,min_eq_left hc] at hH
    exact hH
  obtain ⟨htmin,hw,hdmin,hzmin,hdual⟩ := case_three_constraints C S z (shapeK S) t V
    (Dbar S z) (Wbar S z) rfl hh hP₁ le_rfl (by linarith) hc0 (by linarith)
    hab hde ha hd he rfl
  have hSp : 0<S := by
    have hh := Dbar_le_S hS hS' hz hz'
    linarith [shape_base S]
  have hzp : 0<z := by
    have hh := Dbar_le_S hS hS' hz hz'
    linarith
  have hw' : (1-5/7)*(1+t)≤C.a+C.d+C.e := by
    dsimp [V,t,total] at hh ⊢
    linarith
  exact no_hard_case hS hS' hz hz' ⟨htmin,ht,hw,hdmin,hzmin,hdual,hClip hSp hzp hw'⟩

#print axioms scalar_all_cases
end OSP.Axiality
