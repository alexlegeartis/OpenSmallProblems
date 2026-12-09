import BorsukSevenSmallWeightNoUnsafe

open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThickCertificate

theorem p0_rowEll (i : Fin 14) : p0 i≤rowEll i := by fin_cases i <;> decide +kernel

theorem seven_small_weight_cover {band : Fin 14} {X : Type}
    (v : X → E7) (p : AffineBasis (Fin 8) ℝ E7) (w : Fin 8 → ℝ) {r : ℝ}
    (hr : (rowRLo band:ℝ)≤r) (hR : r≤rowRHi band)
    (hw : ∀ j,0<w j) (hp : ∀ j,w j≤w 0) (hsmall : w 0<p0 band)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hn : ∀ j,‖p j‖=r) (hpd : ∀ j k,‖p j-p k‖^2≤1)
    (hball : ∀ x, ‖v x‖≤r) (hd : ∀ x j, ‖v x-p j‖^2≤1) :
    StrictCover (fun x z => ‖v x-v z‖^2) 44 := by
  classical
  have hh : (p0 band:ℝ)≤rowEll band := by exact_mod_cast p0_rowEll band
  obtain ⟨box,hbox,_,_,hbr,hbR,_,_,hbu,_⟩ := select_weight_box band (p:=(p0 band:ℝ)) le_rfl hh
  have hr' : (box.r:ℝ)≤r := by simpa [hbr] using hr
  have hR' : r≤box.R := by simpa [hbR] using hR
  obtain ⟨hr₀,hR₀,_,hT,hTU,_,_,hsT,hsU,hST,hSU,_,_,_,hJoin⟩ := real_height_data hbox
  have hrmin := hr₀.trans hr'
  have hrmax := hR'.trans hR₀
  have hrp : 0<r := by linarith only [hrmin]
  let e : E7 := r⁻¹ • p 0
  have hunit : ‖e‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrp),hn 0,inv_mul_cancel₀ hrp.ne']
  have hpole : p 0=r • e := by simp [e,smul_smul,mul_inv_cancel₀ hrp.ne']
  let b : ℝ := 1/(2*r)-r
  have hbEq : 2*r*b=1-2*r^2 := by dsimp [b]; field_simp
  obtain ⟨hb0,hb1⟩ := box_b_nonneg_le hrmin hrmax
  have hrr : r^2-b^2≥0 := by
    have hh : (651/1000:ℝ)^2≤r^2 := (sq_le_sq₀ (by norm_num) hrp.le).2 hrmin
    have hbb := (sq_le_sq₀ hb0 (by norm_num : (0:ℝ)≤1171/10000)).2 hb1
    linarith only [hh,hbb]
  let B : ℝ := Real.sqrt (r^2-b^2)
  have hB0 : 0≤B := Real.sqrt_nonneg _
  have hB : B^2=r^2-b^2 := Real.sq_sqrt hrr
  let a (x : X) := ⟪e,v x⟫
  let S (x : X) := ‖radialHorizontal e (v x)‖
  have hc0 (j : Fin 7) : ∑ i,w i*(p i).ofLp j=0 := by
    have H := congrArg (fun z : E7=>z.ofLp j) hc
    simpa [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using H
  have hcn (x : E7) : energy x.ofLp=‖x‖^2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hcd (x z : E7) : sqDistance x.ofLp z.ofLp=‖x-z‖^2 := by
    simp [sqDistance,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ w
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
  have hSafe (x : X) (hA : 0≤a x) (hU : a x≤box.U) :
      ‖v x‖^2+r^2+2*a x*b+2*(17/200)*S x*B≤99999/100000 := by
    let z := radialHorizontal e (v x)
    have hrep (j : Fin 7) : (v x).ofLp j=a x/r*(p 0).ofLp j+z.ofLp j := by
      dsimp only [z]
      rw [radialHorizontal_apply,PiLp.sub_apply,PiLp.smul_apply,hpole,PiLp.smul_apply]
      simp only [smul_eq_mul]
      field_simp
      simp only [a]
      <;> ring
    have hspan : z.ofLp=fun j=>∑ k,p.coord k z*(p k).ofLp j := by
      funext j
      have H := congrArg (fun u : E7=>u.ofLp j) (p.linear_combination_coord_eq_self z)
      simpa only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using H.symm
    have hdot : coordinatesDot z.ofLp (p 0).ofLp=0 := by
      have H : ⟪z,p 0⟫=(0:ℝ) := by
        dsimp only [z]
        rw [hpole,real_inner_smul_right,radialHorizontal_apply,inner_sub_left,
          real_inner_smul_left,real_inner_self_eq_norm_sq,hunit,one_pow,mul_one,real_inner_comm e (v x),sub_self,mul_zero]
      simpa [PiLp.inner_apply,coordinatesDot,RCLike.inner_apply,conj_trivial,mul_comm] using H
    have h := seven_small_no_unsafe (p:=fun i=>(p i).ofLp) (x:=(v x).ofLp) (z:=z.ofLp)
      hr hrp hR hw hW hc0 (fun j=>by rw [hcn,hn])
      (fun j k=>by rw [hcd]; exact hpd j k) (fun j=>by rw [hcd]; exact hd x j)
      (fun j=>hi j (Finset.mem_univ j)) hp hsmall hrep hspan hdot hA (by simpa [hbu] using hU)
      (by rw [hcn]; exact (sq_le_sq₀ (norm_nonneg _) hrp.le).2 (hball x))
      (norm_nonneg _) (hcn z) (by rw [hcn,add_comm]; exact radial_horizontal_norm_sq hunit)
      hbEq hB hB0
    rw [hcn] at h
    linarith only [h]
  have hlens (x : X) : ‖v x‖^2≤1-r^2+2*r*a x := by
    have hd0 := hd x 0
    rw [norm_sub_sq_real,hn 0,hpole,real_inner_smul_right,real_inner_comm e (v x)] at hd0
    dsimp [a]
    linarith only [hd0]
  apply seven_thick_selector v e hunit hrmin hrmax hbEq hb0 hb1 (by linarith only [hB]) hB0 hball hlens
  · intro x hx
    exact hT.le.trans (hTU.trans hx)
  · rintro x z hz (hx|⟨hx,hs⟩)
    · exact seven_thick_high_join hunit hR' hrp.le hT.le (hT.le.trans hTU)
        (hTU.trans hx) hz (hball x) (hball z) hsT.le hsU.le hST hSU hJoin
    · by_cases hU : a x≤box.U
      · exact ((not_lt_of_ge (hSafe x hx.le hU)) hs).elim
      · exact seven_thick_high_join hunit hR' hrp.le hT.le (hT.le.trans hTU)
          (hTU.trans (le_of_not_ge hU)) hz (hball x) (hball z) hsT.le hsU.le hST hSU hJoin
  · intro x z hx hz hx0 hz0 hxf hzf
    exact ((not_lt_of_ge (hSafe x hx0.le hx.le)) hxf).elim

#print axioms seven_small_weight_cover
end OSP.Borsuk.ThickCertificate
