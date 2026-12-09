import BorsukSevenThickHeightBridge
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThickCertificate

theorem seven_thick_region {box : ThickBox} (hbox : box∈boxes)
    {X : Type} (v : X → E7) (p : AffineBasis (Fin 8) ℝ E7)
    (w : Fin 8 → ℝ) (y : Fin 8 → E7) (D : Fin 8 → ℝ)
    {r ell : ℝ} (hr : (box.r:ℝ)≤r) (hR : r≤box.R) (he : ell=1-2*r^2)
    (heU : ell≤box.ell) (hw : ∀ j,0<w j) (hp : ∀ j,w j≤w 0)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hPlo : (box.pLo:ℝ)≤w 0) (hPhi : w 0≤box.pHi) (hpell : w 0≤ell)
    (hn : ∀ j,‖p j‖=r)
    (hY : ∀ j,‖y j‖≤1/(box.H:ℝ))
    (hrepr : ∀ j x,p.coord j x=w j*(1-⟪y j,x⟫))
    (hD : ∀ j,0≤D j) (hrow : ∑ j,w j*D j=ell-w 0)
    (hG : ∀ j,2*⟪p 0,p j⟫=D j-ell+(if j=0 then 1 else 0))
    (hball : ∀ x, ‖v x‖≤r) (hd : ∀ x j, ‖v x-p j‖≤1) :
    StrictCover (fun x z => ‖v x-v z‖^2) 44 := by
  obtain ⟨hr₀,hR₀,hU,hT,hTU,hB₀,hBR,hsT,hsU,hST,hSU,_,_,_,hJoin⟩ := real_height_data hbox
  have hrmin := hr₀.trans hr
  have hrmax := hR.trans hR₀
  have hrp : 0<r := by linarith only [hrmin]
  let e : E7 := r⁻¹ • p 0
  have hunit : ‖e‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrp),hn 0,inv_mul_cancel₀ hrp.ne']
  have hpole : p 0=r • e := by
    simp [e,smul_smul,mul_inv_cancel₀ hrp.ne']
  let b : ℝ := 1/(2*r)-r
  have hbEq : 2*r*b=1-2*r^2 := by
    dsimp [b]; field_simp
  have hbEll : b=ell/(2*r) := by
    rw [he]
    dsimp [b]; field_simp
  obtain ⟨hb0,hb1⟩ := box_b_nonneg_le hrmin hrmax
  have hrr : r^2-b^2≥0 := by
    have hh : (651/1000:ℝ)^2≤r^2 :=
      (sq_le_sq₀ (by norm_num) hrp.le).2 hrmin
    have hbb := (sq_le_sq₀ hb0 (by norm_num : (0:ℝ)≤1171/10000)).2 hb1
    linarith only [hh,hbb]
  let B : ℝ := Real.sqrt (r^2-b^2)
  have hB0 : 0≤B := Real.sqrt_nonneg _
  have hB : B^2=r^2-b^2 := Real.sq_sqrt hrr
  have hBbox : B≤box.b := by
    apply (sq_le_sq₀ hB0 hB₀).mp
    rw [hB]
    exact (rim_monotone hrp hR).trans hBR
  let height (x : X) := ⟪e,v x⟫
  let F (x : X) := ‖v x‖^2+r^2+2*height x*b+2*(17/200)*‖radialHorizontal e (v x)‖*B
  have hgram (x : X) : ⟪v x,p 0⟫=height x*r := by
    rw [hpole,real_inner_smul_right,real_inner_comm, mul_comm]
  have hdistOne (x : X) (j : Fin 8) : ‖v x-p j‖^2≤1 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).2 (hd x j)
    simpa using h
  have hlens (x : X) : ‖v x‖^2≤1-r^2+2*r*height x := by
    have hx := hdistOne x 0
    rw [norm_sub_sq_real,hn 0,hgram] at hx
    linarith only [hx]
  have hrad (x : X) : ‖v x‖^2≤r^2 := (sq_le_sq₀ (norm_nonneg _) hrp.le).2 (hball x)
  have hcontact (x : X) (j : Fin 7) :
      0≤⟪v x,p j.succ⟫+(1-r^2-‖v x‖^2)/2 := by
    have hdj := hdistOne x j.succ
    rw [norm_sub_sq_real] at hdj
    rw [hn j.succ] at hdj
    linarith only [hdj]
  have hu (x : X) (hx : 0≤height x) :=
    box_height_bridges hbox hunit hr hR (hball x) (b:=b) (B:=B) rfl hB hB0 hx
  have hTbad (x : X) (hx : 0<height x) (hf : 99999/100000<F x) : (box.T:ℝ)≤height x :=
    le_of_not_ge (fun hh => (not_lt_of_ge ((hu x hx.le).1 hh)) hf)
  have hQ : radialHorizontal e (p 0)=0 := by
    have hh : ⟪e,e⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hunit,one_pow]
    rw [hpole,radialHorizontal_apply,real_inner_smul_right,hh,mul_one,sub_self]
  have hs (x : X) (hx : (box.T:ℝ)≤height x) : ‖radialHorizontal e (v x)‖≤box.s := by
    have h := radial_horizontal_norm_sq (x:=v x) hunit
    have ha := (sq_le_sq₀ hT.le (hT.le.trans hx)).2 hx
    have hRr := (sq_le_sq₀ hrp.le (hrp.le.trans hR)).2 hR
    exact (sq_le_sq₀ (norm_nonneg _) hsT.le).mp (by linarith only [h,ha,hrad x,hRr,hST])
  have huBad (x : X) (hx : (box.T:ℝ)≤height x) (hf : 99999/100000<F x) :
      (1-r^2-‖v x‖^2)/2-height x*(ell/(2*r))≤(17/200)*(box.b:ℝ)*box.s+1/200000 := by
    rw [←hbEll]
    have H := mul_le_mul (hs x hx) hBbox hB0 hsT.le
    unfold F at hf
    linarith only [hf,H]
  apply seven_thick_selector v e hunit hrmin hrmax hbEq hb0 hb1 (by linarith only [hB]) hB0 hball hlens
  · intro x hx
    exact hT.le.trans (hTU.trans hx)
  · rintro x z hz (hx|⟨hx,hf⟩)
    · exact seven_thick_high_join hunit hR hrp.le hT.le (hT.le.trans hTU)
        (hTU.trans hx) hz (hball x) (hball z) hsT.le hsU.le hST hSU hJoin
    · exact seven_thick_high_join hunit hR hrp.le hT.le (hT.le.trans hTU)
        (hTbad x hx hf) hz (hball x) (hball z) hsT.le hsU.le hST hSU hJoin
  · intro x z hx hz hx0 hz0 hxf hzf
    have hxt := hTbad x hx0 hxf
    have hzt := hTbad z hz0 hzf
    exact seven_thick_box_waist_cover hbox p w y (radialHorizontal e) D hr hR he heU hw hp hW hc
      hPlo hPhi hpell (fun j=>(hn j).le) hY hrepr hD hrow hG hQ (radial_horizontal_contract hunit)
      (hgram x) (hgram z) hxt hx.le hzt hz.le (hrad x) (hrad z) (hcontact x) (hcontact z)
      (huBad x hxt hxf) (huBad z hzt hzf) ⟨(hu x hx0.le).2 hx.le hxf,(hu z hz0.le).2 hz.le hzf⟩
      (radial_horizontal_dist hunit _ _)

#print axioms seven_thick_region
end OSP.Borsuk.ThickCertificate
