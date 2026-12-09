import BorsukSevenSmallWeightCutoffs

open scoped BigOperators
namespace OSP.Borsuk.ThickCertificate

theorem seven_small_no_unsafe {band : Fin 14} {r A S b B : ℝ}
    {p : Fin 8 → Fin 7 → ℝ} {w a : Fin 8 → ℝ} {x z : Fin 7 → ℝ} {i : Fin 8}
    (hr : (rowRLo band:ℝ)≤r) (hrp : 0<r) (hR : r≤rowRHi band)
    (hw : ∀ j,0<w j) (hW : ∑ j,w j=1) (hc : ∀ k,∑ j,w j*p j k=0)
    (hp : ∀ j,energy (p j)=r^2) (hDist : ∀ j k,sqDistance (p j) (p k)≤1)
    (hxDist : ∀ j,sqDistance x (p j)≤1)
    (hmin : ∀ j,w i≤w j) (hmax : ∀ j,w j≤w 0) (hP : w 0<p0 band)
    (hx : ∀ k,x k=A/r*p 0 k+z k) (hz : z=fun k=>∑ j,a j*p j k)
    (hz0 : coordinatesDot z (p 0)=0)
    (hA0 : 0≤A) (hA1 : A≤rowU band) (hL : energy x≤r^2)
    (hS0 : 0≤S) (hS : energy z=S^2) (hLS : A^2+S^2=energy x)
    (hb : 2*r*b=1-2*r^2) (hB : B^2=r^2-b^2) (hB0 : 0≤B) :
    energy x+r^2+2*A*b+2*(17/200)*B*S≤99999/100000 := by
  by_contra! hbad
  obtain ⟨hp₀,hq₁,hq₀,_⟩ := global_small_weight_bounds hW hmin hmax
  obtain ⟨box,hbox,hband,hql,hqh⟩ := select_small_weight_box band hP hp₀ hq₀ hq₁
  have hbk := List.all_eq_true.mp all_small_box_envelopes box hbox
  simp only [smallBoxEnvelopeOK,Bool.and_eq_true,decide_eq_true_eq] at hbk
  obtain ⟨⟨⟨_,_,_,_,_,hboxP,hboxL,_,_,_,_⟩, _⟩,_⟩ := hbk
  have hpH : w 0≤box.ph := by rw [hboxP,hband]; exact hP.le
  have hL0 : (0:ℝ)≤rowRLo band := by
    have h : (0:Rat)≤rowRLo band := by fin_cases band <;> decide +kernel
    exact_mod_cast h
  have hr2 := (sq_le_sq₀ hL0 hrp.le).2 hr
  have hel : 1-2*(rowRLo band:ℝ)^2≤rowEll band := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp rowEll_check band (List.mem_finRange band))
  have hle : 1-2*r^2≤box.ell := by rw [hboxL,hband]; linarith only [hr2,hel]
  have cuts (u h : ℝ) := small_contact_cutoffs (u:=u) (h:=h) hbox
    (by simpa [hband] using hr) (by simpa [hband] using hR) hA0 (by simpa [hband] using hA1)
    hL hS0 hLS hb hB hB0 hbad
  have hSP : 0<S := (cuts 0 0).1
  let u := ((1-energy x-r^2)/2-A*b)/S
  let h := (A/(2*r))/S
  have hu : S*u=(1-energy x-r^2)/2-A*b := by dsimp [u]; field_simp
  have hh : S*h=A/(2*r) := by dsimp [h]; field_simp
  obtain ⟨_,hu0,hh0⟩ := cuts u h
  obtain ⟨hu₀,hu₁⟩ := hu0 hu
  obtain ⟨hh₀,hh₁⟩ := hh0 hh
  have hub : S*u=(1-energy x-r^2)/2-A*(1-2*r^2)/(2*r) := by
    rw [hu]
    field_simp [hrp.ne']
    linear_combination -A*hb
  have hrep (k : Fin 7) : x k=A/r*p 0 k+0*(0:Fin 7→ℝ) k+z k := by simpa using hx k
  have hdot (j : Fin 8) : coordinatesDot (0:Fin 7→ℝ) (p j)=0 := by simp [coordinatesDot]
  have W := seven_small_weight_lens_width hbox hrp hSP hw hW hc hp hDist hxDist hmin hmax hql hqh hpH hle (hw i)
    hrep hdot hz hz0 hub hh hh₀ hh₁ hu₀ hu₁
  linarith only [W,hS]

#print axioms seven_small_no_unsafe
end OSP.Borsuk.ThickCertificate
