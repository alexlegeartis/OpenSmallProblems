import BorsukSevenThickCommonMean
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk
open ThickCertificate

/-- A certified weight/radius box bounds two unsafe waist points in the
thick-facet, large-pole-weight branch. -/
theorem seven_thick_box_waist_cover
    {box : ThickBox} (hbox : box∈boxes)
    (p : AffineBasis (Fin 8) ℝ E7) (w : Fin 8 → ℝ) (y : Fin 8 → E7)
    (Q : E7 →ₗ[ℝ] E7) (D : Fin 8 → ℝ)
    {r ell : ℝ} (hr : (box.r:ℝ)≤r) (hR : r≤box.R) (he : ell=1-2*r^2)
    (heU : ell≤box.ell) (hw : ∀ j,0<w j) (hp : ∀ j,w j≤w 0)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hPlo : (box.pLo:ℝ)≤w 0) (hPhi : w 0≤box.pHi) (hpell : w 0≤ell)
    (hn : ∀ j,‖p j‖≤r) (hY : ∀ j,‖y j‖≤1/(box.H:ℝ))
    (hrepr : ∀ j x,p.coord j x=w j*(1-⟪y j,x⟫))
    (hD : ∀ j,0≤D j) (hrow : ∑ j,w j*D j=ell-w 0)
    (hG : ∀ j,2*⟪p 0,p j⟫=D j-ell+(if j=0 then 1 else 0))
    (hQ0 : Q (p 0)=0) (hQ : ∀ x,‖Q x‖≤‖x‖)
    {x z : E7} {a b : ℝ}
    (hXa : ⟪x,p 0⟫=a*r) (hZb : ⟪z,p 0⟫=b*r)
    (ha : (box.T:ℝ)≤a) (haU : a≤box.U) (hb : (box.T:ℝ)≤b) (hbU : b≤box.U)
    (hxr : ‖x‖^2≤r^2) (hzr : ‖z‖^2≤r^2)
    (hxs : ∀ j : Fin 7, 0≤⟪x,p j.succ⟫+(1-r^2-‖x‖^2)/2)
    (hzs : ∀ j : Fin 7, 0≤⟪z,p j.succ⟫+(1-r^2-‖z‖^2)/2)
    (hxunsafe : (1-r^2-‖x‖^2)/2-a*(ell/(2*r))≤(17/200)*(box.b:ℝ)*box.s+1/200000)
    (hzunsafe : (1-r^2-‖z‖^2)/2-b*(ell/(2*r))≤(17/200)*(box.b:ℝ)*box.s+1/200000)
    (hF : let R : ℝ := box.R; let U : ℝ := box.U
      let F := 2*R^2+2*U*(1/(2*R)-R)+2*(17/200)*(box.b:ℝ)*box.su
      r^2-‖x‖^2≤F-1+1/100000 ∧ r^2-‖z‖^2≤F-1+1/100000)
    (hdist : ‖x-z‖^2=(a-b)^2+‖Q x-Q z‖^2) :
    ‖x-z‖^2≤99999/100000 := by
  classical
  let P := w 0
  let Cx : ℝ := (1-r^2-‖x‖^2)/2
  let Cz : ℝ := (1-r^2-‖z‖^2)/2
  let l (j : Fin 7) := w j.succ*(⟪x,p j.succ⟫+Cx)
  let m (j : Fin 7) := w j.succ*(⟪z,p j.succ⟫+Cz)
  let Y (j : Fin 7) := Q (y j.succ)
  have hK := ThickCertificate.ok_of_mem hbox
  unfold ThickCertificate.ok at hK
  obtain ⟨hr0,_,hH0,hT0,_,_,_,_,_,hP0,_,hB0,_,hS0,_,_,_,_,_,hY0,hDy,_,_,_,_,_,_,_⟩ :=
    of_decide_eq_true hK
  have hrl : (0:ℝ)<box.r := by exact_mod_cast hr0
  have hrp : 0<r := hrl.trans_le hr
  have hTp : (0:ℝ)<box.T := by exact_mod_cast hT0
  have hHp : (0:ℝ)<box.H := by exact_mod_cast hH0
  have hPbig : (box.pHi:ℝ)<1/2 := by
    have hh : (box.pHi:ℝ)<((1/2:Rat):ℝ) := Rat.cast_lt.mpr hP0
    norm_num at hh
    exact hh
  have hP1 : P≤1 := by linarith only [hPhi,hPbig]
  have hY' : (1:ℝ)/box.H≤box.y := by exact_mod_cast hY0
  have hDy' : (box.y:ℝ)≤box.diam := by exact_mod_cast hDy
  have hBp : 0≤(box.b:ℝ) := by exact_mod_cast hB0
  have hSp : 0≤(box.s:ℝ) := by exact_mod_cast hS0
  have hmass (c α : ℝ) (ha₀ : 0≤α) (ha₁ : α≤box.U)
      (hu : c-α*(ell/(2*r))≤(17/200)*(box.b:ℝ)*box.s+1/200000) :
      (1-P)*c-P*α*r≤box.delta := by
    have hj := box_mass_bound hbox hPlo hP1 heU hpell hr ha₀ ha₁ hBp le_rfl hSp le_rfl hu
    have hEq : (1-P)*c-P*α*r=(1-P)*(c-α*(ell/(2*r)))+α/(2*r)*(ell-P) := by
      rw [he]
      field_simp [hrp.ne']
      <;> ring
    rwa [←hEq] at hj
  have hl (j : Fin 7) : 0≤l j := mul_nonneg (hw _).le (hxs j)
  have hm (j : Fin 7) : 0≤m j := mul_nonneg (hw _).le (hzs j)
  have hlM : ∑ j,l j≤box.delta := by
    change (∑ j : Fin 7,w j.succ*(⟪x,p j.succ⟫+Cx))≤_
    rw [seven_thick_waist_mass p w hW hc,hXa]
    simpa [P,mul_assoc] using hmass Cx a (hTp.le.trans ha) haU hxunsafe
  have hmM : ∑ j,m j≤box.delta := by
    change (∑ j : Fin 7,w j.succ*(⟪z,p j.succ⟫+Cz))≤_
    rw [seven_thick_waist_mass p w hW hc,hZb]
    simpa [P,mul_assoc] using hmass Cz b (hTp.le.trans hb) hbU hzunsafe
  have hδ : (0:ℝ)≤box.delta := (Finset.sum_nonneg fun j _=>hl j).trans hlM
  have hYd (j : Fin 7) : ‖Y j‖≤box.diam := ((hQ _).trans ((hY _).trans hY')).trans hDy'
  have hdiam : (0:ℝ)≤box.diam := (norm_nonneg _).trans (hYd 0)
  have hYY (i j : Fin 7) : ‖Y i-Y j‖≤box.diam := by
    by_cases e : i=j
    · subst j; simp [hdiam]
    have hj : i.succ≠j.succ := fun h=>e (Fin.succ_injective _ h)
    obtain ⟨z,hz,hzi,hzj⟩ := two_facets_share_mean p w y hj hrp.le (hPhi.trans_lt hPbig) hw hp hn hrepr
    have hzB := hz.trans (box_mean_bound hbox hrp.le hR (hw 0).le hPhi)
    have hy := box_dual_extent hbox ((hY _).trans hY') ((hY _).trans hY') hzB hzi hzj
    change ‖Q (y i.succ)-Q (y j.succ)‖≤_
    rw [←map_sub]
    exact (hQ _).trans hy
  have hYpole := (seven_thick_pole_dual_bound p w y D Q hHp (fun j=>(hw j).le) hD
      (fun j=>(hQ _).trans (hY j)) hW hc hrepr hQ0 hrow hG).trans
      (box_pole_bound hbox hPlo heU le_rfl (sub_nonneg.mpr hpell))
  have hdx := seven_thick_support_chart p w y hW hc hrepr Q x Cx
  have hdz := seven_thick_support_chart p w y hW hc hrepr Q z Cz
  rw [hXa] at hdx
  rw [hZb] at hdz
  have hdx' : Q x = -(Cx+a*r) • (w 0 • Q (y 0))-∑ j,l j • Y j := by
    rw [hdx]
    simp only [l,m,Y,smul_smul]
    congr 2
    ring
  have hdz' : Q z = -(Cz+b*r) • (w 0 • Q (y 0))-∑ j,m j • Y j := by
    rw [hdz]
    simp only [l,m,Y,smul_smul]
    congr 2
    ring
  have hv : |a-b|≤(box.U:ℝ)-box.T := abs_le.mpr ⟨by linarith only [ha,hbU],by linarith only [haU,hb]⟩
  have hv₂ := thick_support_horizontal_bound Y l m (w 0 • Q (y 0)) (Q x) (Q z)
      hYpole hδ hdiam hl hm hlM hmM hYd hYY hdx' hdz'
  have hh := box_shift_bound hbox hrp.le hR ha haU hb hbU hxr hzr hF
  have hL : 0≤((box.ell:ℝ)-box.pLo)*box.y := (norm_nonneg _).trans hYpole
  have hdistH : ‖Q x-Q z‖ ≤ (box.ctrl:ℝ)*(box.ell-box.pLo)*box.y+box.delta*box.diam := by
    exact hv₂.trans (by simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_right hh hL) (le_rfl : (box.delta:ℝ)*box.diam ≤ _))
  apply le_trans _ (box_final_bound hbox (abs_nonneg _) (norm_nonneg _) hv hdistH)
  rw [hdist,sq_abs]

#print axioms seven_thick_box_waist_cover
end OSP.Borsuk
