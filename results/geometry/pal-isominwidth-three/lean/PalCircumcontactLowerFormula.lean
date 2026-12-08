import PalCircumcontactFaceGroups
import PalCircumcontactScale

namespace OSP.PalCircumcontact
open scoped BigOperators
noncomputable section

def radiusCoeff (X : ℝ) : ℝ := Real.sqrt ((3-X)/8)
def areaMaxCoeff : ℝ := Real.sqrt 3/4
def faceCoeff (z : ℝ) : ℝ := faceRoot z/4
def surfaceCoeff (E : ℝ) : ℝ := 2*(areaMaxCoeff+faceCoeff E)
def volumeCoeffLower (E : ℝ) : ℝ := Real.sqrt ((1-E)*(1+E/2))/(6*Real.sqrt 2)
def volumeCoeffUpper (E F : ℝ) : ℝ :=
  let m := 1-E/6
  Real.sqrt (min (m^3) (detCapValue m F))/(6*Real.sqrt 2)
def stripWidthCoeff (E u : ℝ) : ℝ :=
  Real.sqrt (1-E/6-2*u/(3*(1+E/2)))/Real.sqrt 2
def incidenceWeight (E X b : ℝ) : ℝ :=
  let A := 2*faceCoeff (max 0 (E-b))
  let B := 2*faceCoeff E
  min (2*((1+X)/4)/(1+b)) (A/(A+B))
def scaleFaceLoss (d R V S W : ℝ) : ℝ :=
  S*(max 0 (1-d*R-d*(3*V*W/S)))^2
def syntheticLower (d E X u b F : ℝ) : ℝ :=
  let R := radiusCoeff X
  let A := areaMaxCoeff
  let S := surfaceCoeff E
  let V := volumeCoeffUpper E F
  let W := incidenceWeight E X b
  let SA := 2*faceCoeff (max 0 (E-b))
  let SB := 2*faceCoeff E
  let h := d*stripWidthCoeff E u
  let Q := 3*d^3*volumeCoeffLower E*((1-h)^2/(h*(1+h)))
  let J := d^3*V*E^3/(8*(1-E)^2)
  d^2*(1-d*R)*S/3 +
  (19/27)*(1-d*R)*max (scaleFaceLoss d R V S 1)
    (scaleFaceLoss d R V SA W+scaleFaceLoss d R V SB (1-W))/A +
  max (Q/3) ((Q-J)/2)

theorem scale_faceLoss_decreasing (d D R V S W : ℝ) (hdD : d≤D)
    (hR : 0≤R) (hV : 0≤V) (hS : 0≤S) (hW : 0≤W) :
    scaleFaceLoss D R V S W ≤ scaleFaceLoss d R V S W := by
  unfold scaleFaceLoss
  have h := mul_le_mul_of_nonneg_right hdD hR
  have h' := mul_le_mul_of_nonneg_right hdD (by positivity : 0≤3*V*W/S)
  have hg : 1-D*R-D*(3*V*W/S) ≤ 1-d*R-d*(3*V*W/S) := by linarith only [h,h']
  have hp := max_le_max (show (0:ℝ) ≤ 0 from le_rfl) hg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hp _) hS

theorem scale_edge_contribution (d D k c : ℝ) (hd : 0<d) (hD : d≤D)
    (hk : 0<k) (hc : 0≤c) (hh : 1/2≤d*k) (hh' : D*k≤1) :
    3*D^3*c*((1-D*k)^2/(D*k*(1+D*k))) ≤
      3*d^3*c*((1-d*k)^2/(d*k*(1+d*k))) := by
  have hq := synthetic_edge (d*k) (D*k) hh (mul_le_mul_of_nonneg_right hD hk.le) hh'
  have rew (a : ℝ) (ha : 0<a) (hA : 0<a*k) :
      3*a^3*c*((1-a*k)^2/(a*k*(1+a*k))) =
        (3*c/k^3)*((a*k)^2*(1-a*k)^2/(1+a*k)) := by
    have hn : (1+a*k)≠0 := by positivity
    field_simp
    <;> ring
  rw [rew d hd (mul_pos hd hk),rew D (hd.trans_le hD) (mul_pos (hd.trans_le hD) hk)]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem synthetic_lower_decreasing (d D E X u b F : ℝ)
    (hd : 0<d) (hdD : d≤D)
    (hE : E ∈ Set.Icc 0 (39/100)) (hx : X ∈ Set.Icc 0 (3249/20000))
    (hb : 0≤b) (hbE : b≤E)
    (hR : 2/3≤d*radiusCoeff X) (hr : 0≤1-D*radiusCoeff X)
    (hh : 1/2≤d*stripWidthCoeff E u) (hh' : D*stripWidthCoeff E u≤1) :
    syntheticLower D E X u b F ≤ syntheticLower d E X u b F := by
  let R := radiusCoeff X
  let A := areaMaxCoeff
  let S := surfaceCoeff E
  let V := volumeCoeffUpper E F
  let W := incidenceWeight E X b
  let SA := 2*faceCoeff (max 0 (E-b))
  let SB := 2*faceCoeff E
  let k := stripWidthCoeff E u
  let f := fun a : ℝ => 3*a^3*volumeCoeffLower E*((1-a*k)^2/(a*k*(1+a*k)))
  let j := fun a : ℝ => a^3*V*E^3/(8*(1-E)^2)
  let B := fun a : ℝ => max (scaleFaceLoss a R V S 1)
    (scaleFaceLoss a R V SA W+scaleFaceLoss a R V SB (1-W))
  have hR0 : 0≤R := Real.sqrt_nonneg _
  have hA0 : 0<A := by unfold A areaMaxCoeff; positivity
  have hS0 : 0≤S := by unfold S surfaceCoeff areaMaxCoeff faceCoeff faceRoot; positivity
  have hV0 : 0≤V := by unfold V volumeCoeffUpper; positivity
  have hSA0 : 0≤SA := by unfold SA faceCoeff faceRoot; positivity
  have hSB0 : 0≤SB := by unfold SB faceCoeff faceRoot; positivity
  have hW0 : 0≤W := by
    unfold W incidenceWeight
    apply le_min
    · have := hx.1
      positivity
    · exact div_nonneg hSA0 (add_nonneg hSA0 hSB0)
  have hWt : W≤1 := by
    unfold W incidenceWeight
    apply (min_le_right _ _).trans
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hSB0) (add_nonneg hSA0 hSB0)
  have hw' : 0≤1-W := sub_nonneg.mpr hWt
  have hk : 0<k := by
    by_contra! hk
    have H := mul_nonpos_of_nonneg_of_nonpos hd.le hk
    linarith only [H,hh]
  have hf : f D ≤ f d := scale_edge_contribution d D k _ hd hdD hk
    (by unfold volumeCoeffLower; positivity) hh hh'
  have hj : j d≤j D := by
    have hp := pow_le_pow_left₀ hd.le hdD 3
    have he := hE.1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hV0) (pow_nonneg he _)) (by positivity)
  have hB : B D≤B d := max_le_max (scale_faceLoss_decreasing d D R V S 1 hdD hR0 hV0 hS0 (by norm_num))
    (add_le_add (scale_faceLoss_decreasing d D R V SA W hdD hR0 hV0 hSA0 hW0)
      (scale_faceLoss_decreasing d D R V SB (1-W) hdD hR0 hV0 hSB0 hw'))
  have hB0 : 0≤B d := (show 0≤scaleFaceLoss d R V S 1 by unfold scaleFaceLoss; positivity).trans (le_max_left _ _)
  have hrad : 1-D*R≤1-d*R := by
    have h := mul_le_mul_of_nonneg_right hdD hR0
    linarith only [h]
  have hrD : 0≤1-D*R := hr
  have hbonus : (19/27:ℝ)*(1-D*R)*B D/A ≤ (19/27:ℝ)*(1-d*R)*B d/A := by
    apply div_le_div_of_nonneg_right ?_ hA0.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrad (by norm_num)) hB
      (by linarith [show 0 ≤ scaleFaceLoss D R V S 1 by unfold scaleFaceLoss; positivity,
        le_max_left (scaleFaceLoss D R V S 1) (scaleFaceLoss D R V SA W+scaleFaceLoss D R V SB (1-W))])
      (by have h := hrD.trans hrad; positivity)
  have hsmono := synthetic_surface d D R hd hdD (by simpa only [mul_comm] using hR)
  have hsmono' : D^2*(1-D*R)≤d^2*(1-d*R) := by simpa only [mul_comm R D,mul_comm R d] using hsmono
  have hsurf : D^2*(1-D*R)*S/3≤d^2*(1-d*R)*S/3 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmono' hS0)
      (by norm_num)
  change _ + _ + max (f D/3) ((f D-j D)/2) ≤ _ + _ + max (f d/3) ((f d-j d)/2)
  exact add_le_add (add_le_add hsurf hbonus)
    (max_le_max (div_le_div_of_nonneg_right hf (by norm_num))
       (div_le_div_of_nonneg_right (sub_le_sub hf hj) (by norm_num)))

-- The area and volume constants below are evaluated in the actual geometry,
-- or at the synthetic diameter, with the same shape statistics.
def explicitLower (E X b r A A0 A1 Vmin Vmax h : ℝ) : ℝ :=
  let ST := 2*(A+A0)
  let SA := 2*A1
  let SB := 2*A0
  let ell := 1/4*(1+X)
  let W := min ((2*ell)/(1+b)) (SA/(SA+SB))
  let PP := fun s w : ℝ => s*(max 0 (r-((3*Vmax)*w/s)))^2
  let Q := 3*(Vmin*((1-h)^2/(h*(1+h))))
  let J := Vmax*(E*E^2)/(8*(1-E)^2)
  (1/3*(r*ST)+(19/27*r)*max (PP ST 1) (PP SA W+PP SB (1-W))/A) +
    max (1/3*Q) (1/2*(Q-J))

private theorem eval_D (v : ℕ→ℝ) : evalReal v diamC=D569 := by
  norm_num [diamC,goalC,evalReal,ee,D569,C569]
  ring

private theorem eval_Amax (v : ℕ→ℝ) : evalReal v maxArea=D569^2*areaMaxCoeff := by
  simp only [maxArea,diam2,evalReal,ee,eval_D,areaMaxCoeff]
  norm_num
  ring

private theorem eval_heronD (v : ℕ→ℝ) (z : Expr)
    (hz : 0≤3-2*evalReal v z-(evalReal v z)^2) :
    evalReal v (heronC z) = D569^2*faceCoeff (evalReal v z) := by
  simp only [heronC,faceCoeff,faceRoot,evalReal,diam2,eval_D,ee]
  norm_num
  rw [max_eq_right hz]
  ring

private theorem eval_regularV (v : ℕ→ℝ) : evalReal v regularVol=D569^3/(6*Real.sqrt 2) := by
  simp only [regularVol,diam2,evalReal,eval_D,ee]
  norm_num
  ring

set_option maxHeartbeats 1000000 in
theorem eval_lower_explicit (E X u b F : ℝ)
    (hE : E ∈ Set.Icc 0 (39/100)) (hb : 0≤b) (hbE : b≤E) :
    evalReal (realInputs E X u b F) lowerExpr =
    explicitLower E X b (1-D569*radiusCoeff X) (D569^2*areaMaxCoeff)
      (D569^2*faceCoeff E) (D569^2*faceCoeff (max 0 (E-b)))
      (D569^3*volumeCoeffLower E) (D569^3*volumeCoeffUpper E F)
      (D569*stripWidthCoeff E u) := by
  have h0 : 0≤3-2*E-E^2 := by
    have h := pow_le_pow_left₀ hE.1 hE.2 2
    linarith only [h,hE.2]
  have h1 : 0≤3-2*(max 0 (E-b))-(max 0 (E-b))^2 := by
    have hh : max 0 (E-b)≤E := max_le hE.1 (by linarith only [hb])
    have h := pow_le_pow_left₀ (le_max_left _ _) (hh.trans hE.2) 2
    linarith only [h,hh.trans hE.2]
  let v := realInputs E X u b F
  have hE0 : 0≤3-2*evalReal v Eparam-(evalReal v Eparam)^2 := h0
  have hE1 : 0≤3-2*evalReal v (Expr.positive (Expr.minus Eparam Pparam))-
      (evalReal v (Expr.positive (Expr.minus Eparam Pparam)))^2 := h1
  change evalReal v lowerExpr = _
  simp only [lowerExpr,evalReal, eval_heronD v Eparam hE0,
    eval_heronD v (Expr.positive (Expr.minus Eparam Pparam)) hE1,
    eval_regularV,eval_D,eval_Amax]
  dsimp only [v]
  simp only [Eparam,Xparam,Tparam,Pparam,Fparam,ee,evalReal,realInputs]
  dsimp only [explicitLower,radiusCoeff,volumeCoeffUpper,volumeCoeffLower,stripWidthCoeff,detCapValue]
  norm_num
  ring_nf

theorem explicit_lower_scaling (d E X u b F : ℝ) (hd : 0<d) :
    explicitLower E X b (1-d*radiusCoeff X) (d^2*areaMaxCoeff)
      (d^2*faceCoeff E) (d^2*faceCoeff (max 0 (E-b)))
      (d^3*volumeCoeffLower E) (d^3*volumeCoeffUpper E F)
      (d*stripWidthCoeff E u) = syntheticLower d E X u b F := by
  let R := radiusCoeff X
  let A := areaMaxCoeff
  let S := surfaceCoeff E
  let V := volumeCoeffUpper E F
  let W := incidenceWeight E X b
  let SA := 2*faceCoeff (max 0 (E-b))
  let SB := 2*faceCoeff E
  let h := d*stripWidthCoeff E u
  let Q := 3*d^3*volumeCoeffLower E*((1-h)^2/(h*(1+h)))
  let J := d^3*V*E^3/(8*(1-E)^2)
  let B := fun s w : ℝ => (d^2*s)*(max 0 (1-d*R-3*(d^3*V)*w/(d^2*s)))^2
  have hST : 2*(d^2*areaMaxCoeff+d^2*faceCoeff E)=d^2*S := by unfold S surfaceCoeff; ring
  have hSA : 2*(d^2*faceCoeff (max 0 (E-b)))=d^2*SA := by unfold SA; ring
  have hSB : 2*(d^2*faceCoeff E)=d^2*SB := by unfold SB; ring
  have hw : min ((2*(1/4*(1+X)))/(1+b)) (d^2*SA/(d^2*SA+d^2*SB))=W := by
    rw [←mul_add,mul_div_mul_left _ _ (pow_ne_zero _ hd.ne')]
    unfold W incidenceWeight SA SB
    congr 1
    ring
  have hB (s w : ℝ) : B s w=d^2*scaleFaceLoss d R V s w := by
    unfold B scaleFaceLoss
    have he : 3*(d^3*V)*w/(d^2*s) = d*(3*V*w/s) := by
      rw [show 3*(d^3*V)*w=d^2*(d*(3*V*w)) by ring,
        mul_div_mul_left _ _ (pow_ne_zero _ hd.ne'),mul_div_assoc]
    rw [he]
    ring
  dsimp only [explicitLower]
  rw [hST,hSA,hSB,hw]
  have hq : 3*(d^3*volumeCoeffLower E*((1-h)^2/(h*(1+h))))=Q := by dsimp [Q]; ring
  have hj : d^3*V*(E*E^2)/(8*(1-E)^2)=J := by dsimp [J]; ring
  change (1/3*((1-d*R)*(d^2*S))+(19/27*(1-d*R))*
      max (B S 1) (B SA W+B SB (1-W))/(d^2*A))+
      max (1/3*(3*(d^3*volumeCoeffLower E*((1-h)^2/(h*(1+h))))))
        (1/2*(3*(d^3*volumeCoeffLower E*((1-h)^2/(h*(1+h))))-d^3*V*(E*E^2)/(8*(1-E)^2))) = _
  rw [hq,hj,hB,hB,hB,←mul_add,←mul_max_of_nonneg (scaleFaceLoss d R V S 1)
    (scaleFaceLoss d R V SA W+scaleFaceLoss d R V SB (1-W)) (sq_nonneg d)]
  have hb : ∀ m : ℝ, (19/27*(1-d*R))*(d^2*m)/(d^2*A)=(19/27)*(1-d*R)*m/A := by
    intro m
    rw [show (19/27*(1-d*R))*(d^2*m)=d^2*((19/27)*(1-d*R)*m) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hd.ne')]
  rw [hb]
  change _ = d^2*(1-d*R)*S/3 +
    (19/27)*(1-d*R)*max (scaleFaceLoss d R V S 1)
      (scaleFaceLoss d R V SA W+scaleFaceLoss d R V SB (1-W))/A +
    max (Q/3) ((Q-J)/2)
  ring_nf

theorem lower_certificate_eval (E X u b F : ℝ) (hE : E∈Set.Icc 0 (39/100))
    (hb : 0≤b) (hbE : b≤E) :
    evalReal (realInputs E X u b F) lowerExpr = syntheticLower D569 E X u b F :=
  (eval_lower_explicit E X u b F hE hb hbE).trans (explicit_lower_scaling D569 E X u b F (by unfold D569 C569; positivity))

#print axioms synthetic_lower_decreasing
end
end OSP.PalCircumcontact
