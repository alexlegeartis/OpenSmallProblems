import PalCircumcontactFaces

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem contactWeight_lower_eighth (p : Fin 4→Space) (d R : ℝ) (hd : 0<d)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hR : ∀ i,‖p i‖=R)
    (w : Fin 4→ℝ) (hw : (∑ i,w i)=1) (hw0 : ∀ i,0≤w i) (hbal : (∑ i,w i • p i)=0)
    (hξ : xi R d≤3249/20000) (i : Fin 4) :
    (1/8:ℝ)≤w i := by
  have h (j : Fin 4) : w j≤(1+xi R d)/4 := by
    have hS : 0≤∑ k,w k*deficit p d j k :=
      sum_nonneg (fun k _ => mul_nonneg (hw0 k) (deficit_nonneg p d hd hp j k))
    linarith only [hS,deficit_row p w R d hd hR hw hbal j]
  rw [Fin.sum_univ_four] at hw
  fin_cases i
  · change (1/8:ℝ)≤w 0; linarith only [h 1,h 2,h 3,hw,hξ]
  · change (1/8:ℝ)≤w 1; linarith only [h 0,h 2,h 3,hw,hξ]
  · change (1/8:ℝ)≤w 2; linarith only [h 0,h 1,h 3,hw,hξ]
  · change (1/8:ℝ)≤w 3; linarith only [h 0,h 1,h 2,hw,hξ]

theorem faceHeight_floor (p : Fin 4→Space) (d R : ℝ) (hd : 0<d)
    (h23 : (23/20:ℝ)<d) (hp : ∀ i j, ‖p i-p j‖≤d) (hR : ∀ i,‖p i‖=R)
    (w : Fin 4→ℝ) (hw : (∑ i,w i)=1) (hw0 : ∀ i,0≤w i) (hbal : (∑ i,w i • p i)=0)
    (hξ : xi R d≤3249/20000) (hM : gramSolid p d)
    (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i : Fin 4) :
    (9/100:ℝ)<faceHeight p d hM w i := by
  let E := deficitSum p d
  let a := Real.sqrt (gScale d)
  let v := ‖outwardFace p d hM i‖
  have hw8 := contactWeight_lower_eighth p d R hd hp hR w hw hw0 hbal hξ i
  have hs : 0<gScale d := by unfold gScale; positivity
  have ha : 0<a := Real.sqrt_pos.mpr hs
  have ha2 : a^2=gScale d := Real.sq_sqrt hs.le
  have ha' : (81/200:ℝ)<a := by
    apply (sq_lt_sq₀ (by norm_num) ha.le).1
    rw [ha2]
    unfold gScale
    have hh := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤23/20) hd.le).2 h23
    linarith only [hh]
  have hv : 0<v := faceNormal_norm_pos p d hd hp hM hE i
  have hn : normSq3 (refSign i)=3 := by
    fin_cases i <;> norm_num [normSq3,refSign,Fin.sum_univ_three,Matrix.cons_val_two]
  have H := (actual_dual_norm_bounds p d hd hp hM hE (refSign i)).2
  rw [hn] at H
  have hE' : E≤39/100 := hE.2
  have hE0 : 0<1-E := by dsimp [E]; have := hE.2; linarith
  have hL : 3/(1-E)≤(9/4:ℝ)^2 := (div_le_iff₀ hE0).2 (by dsimp [E]; linarith only [hE.2])
  have hv' : v≤(9/4)*a := by
    apply (sq_le_sq₀ hv.le (by positivity)).1
    rw [mul_pow,ha2]
    have hQ := H.trans (mul_le_mul_of_nonneg_left hL hs.le)
    dsimp [v,outwardFace]
    simpa only [norm_neg,mul_comm] using hQ
  unfold faceHeight
  change (9/100:ℝ)<4*gScale d*w i/v
  apply (lt_div_iff₀ hv).2
  rw [←ha2]
  have hX := mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤9/100)
  have hY := mul_lt_mul_of_pos_left ha' ha
  have hW := mul_le_mul_of_nonneg_left hw8 hs.le
  rw [←ha2] at hW
  nlinarith only [hX,hY,hW,ha2]

#print axioms faceHeight_floor
end
end OSP.PalCircumcontact
