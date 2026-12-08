import PalCircumcontactShape
import Mathlib.Analysis.Matrix.Spectrum
namespace OSP.PalCircumcontact
noncomputable section

theorem pair_one_box (x y z : ℝ) (hx : x∈Set.Icc 0 1) (hy : y∈Set.Icc 0 1) (hz : z∈Set.Icc 0 1)
    (hs : x+y+z=5/3) : 2/3≤x*y+x*z+y*z := by
  let t := x+y
  have hz' : z=5/3-t := by dsimp [t]; linarith only [hs]
  have ht₀ : 2/3≤t := by linarith only [hz',hz.2]
  have ht₁ : t≤5/3 := by linarith only [hz',hz.1]
  have hsum : x*y+x*z+y*z=x*y+t*(5/3-t) := by rw [←hz']; dsimp [t]; ring
  rw [hsum]
  by_cases ht : t≤1
  · have hag := mul_nonneg (sub_nonneg.mpr ht₀) (sub_nonneg.mpr ht)
    nlinarith only [hag,mul_nonneg hx.1 hy.1]
  · have hxy : t-1≤x*y := by
      dsimp [t]; nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
    have hag := mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (sub_nonneg.mpr ht₁)
    nlinarith only [hag,hxy]

theorem determinant_lower3 (E x y z : ℝ) (hE : E∈Set.Icc 0 1)
    (hx : x∈Set.Icc (1-E) (1+E/2)) (hy : y∈Set.Icc (1-E) (1+E/2))
    (hz : z∈Set.Icc (1-E) (1+E/2)) (hS : x+y+z=3-E/2) :
    (1-E)*(1+E/2)≤x*y*z := by
  by_cases h0 : E=0
  · subst E
    have ex : x=1 := by linarith only [hx.1,hx.2]
    have ey : y=1 := by linarith only [hy.1,hy.2]
    have ez : z=1 := by linarith only [hz.1,hz.2]
    simp [ex,ey,ez]
  let a := 1-E
  let b := 3*E/2
  let X := (x-a)/b
  let Y := (y-a)/b
  let Z := (z-a)/b
  have ha : 0≤a := sub_nonneg.mpr hE.2
  have hb : 0<b := by dsimp [b]; have := lt_of_le_of_ne hE.1 (Ne.symm h0); positivity
  have ht (t : ℝ) (ht : t∈Set.Icc a (1+E/2)) : (t-a)/b∈Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hb.le,(div_le_iff₀ hb).2 (by
      dsimp [a,b] at *; nlinarith only [ht.2])⟩
  have hX := ht x hx
  have hY := ht y hy
  have hZ := ht z hz
  have ex : x=a+b*X := by dsimp [X]; field_simp; ring
  have ey : y=a+b*Y := by dsimp [Y]; field_simp; ring
  have ez : z=a+b*Z := by dsimp [Z]; field_simp; ring
  have hsum : X+Y+Z=5/3 := by
    apply mul_left_cancel₀ hb.ne'
    have hh : b*(5/3)=(3-E/2)-3*a := by dsimp [a,b]; ring
    rw [hh]
    linarith only [ex,ey,ez,hS,show b*(X+Y+Z)=b*X+b*Y+b*Z by ring]
  have hp := pair_one_box X Y Z hX hY hZ hsum
  have hprod : x*y*z = a^3+a^2*b*(5/3)+a*b^2*(X*Y+X*Z+Y*Z)+b^3*(X*Y*Z) := by
    rw [ex,ey,ez]
    linear_combination a^2*b*hsum
  have hF : a^3+a^2*b*(5/3)+a*b^2*(2/3)=(1-E)*(1+E/2) := by dsimp [a,b]; ring
  rw [← hF,hprod]
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sq_nonneg b)),
    mul_nonneg (pow_nonneg hb.le 3) (mul_nonneg (mul_nonneg hX.1 hY.1) hZ.1)]

theorem cubic_deviation_sq (x y z : ℝ) (h : x+y+z=0) :
    54*(x*y*z)^2 ≤ (x^2+y^2+z^2)^3 := by
  have hz : z= -x-y := by linarith only [h]
  rw [hz]
  have h' := sq_nonneg ((x-y)*(y-(-x-y))*((-x-y)-x))
  nlinarith only [h',show
      (x^2+y^2+(-x-y)^2)^3-54*(x*y*(-x-y))^2=2*((x-y)*(y-(-x-y))*((-x-y)-x))^2 by ring]

theorem cubic_deviation_upper (x y z : ℝ) (h : x+y+z=0) :
    let F := x^2+y^2+z^2
    x*y*z ≤ F*Real.sqrt F/(3*Real.sqrt 6) := by
  let F := x^2+y^2+z^2
  have hf : 0≤F := by dsimp [F]; positivity
  have hs : (Real.sqrt 6)^2=(6:ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0<3*Real.sqrt 6 := by positivity
  change x*y*z≤F*Real.sqrt F/(3*Real.sqrt 6)
  apply (le_div_iff₀ hp).2
  by_cases hsgn : 0≤x*y*z
  · apply (sq_le_sq₀ (mul_nonneg hsgn hp.le) (mul_nonneg hf (Real.sqrt_nonneg _))).mp
    simp only [mul_pow,hs,Real.sq_sqrt hf]
    have H := cubic_deviation_sq x y z h
    change 54*(x*y*z)^2≤F^3 at H
    nlinarith only [H,show F^2*F=F^3 by ring]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsgn) hp.le).trans (mul_nonneg hf (Real.sqrt_nonneg _))

#print axioms determinant_lower3
#print axioms cubic_deviation_upper
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section

def detCapValue (m F : ℝ) := m^3-m*F/2+F*Real.sqrt F/(3*Real.sqrt 6)

theorem detCap_antitone (m f g : ℝ) (hm : 0≤m) (hf : 0≤f) (hfg : f≤g) (hfg' : g≤6*m^2) :
    detCapValue m g≤detCapValue m f := by
  let x := Real.sqrt f
  let y := Real.sqrt g
  let S := Real.sqrt 6
  have hx : 0≤x := Real.sqrt_nonneg _
  have hy : 0≤y := Real.sqrt_nonneg _
  have hxy : x≤y := Real.sqrt_le_sqrt hfg
  have hxx : x^2=f := Real.sq_sqrt hf
  have hyy : y^2=g := Real.sq_sqrt (hf.trans hfg)
  have hs : S^2=6 := Real.sq_sqrt (by norm_num)
  have hp : 0<S := Real.sqrt_pos.mpr (by norm_num)
  have hY : y≤S*m := (sq_le_sq₀ hy (mul_nonneg hp.le hm)).mp (by rw [hyy,mul_pow,hs]; exact hfg')
  have hpx : 0≤y-x := sub_nonneg.mpr hxy
  have hpol : (2:ℝ)*(y^2+x*y+x^2)≤3*y*(y+x) := by
    nlinarith only [mul_nonneg hpx (show 0≤2*x+y by positivity)]
  have hpol' : 3*y*(y+x)≤3*(S*m)*(y+x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (hpol.trans hpol') hpx
  have hdiff : 2*(y^3-x^3)≤3*S*m*(g-f) := by rw [←hyy,←hxx]; nlinarith only [hh]
  unfold detCapValue
  change m^3-m*g/2+g*y/(3*S)≤m^3-m*f/2+f*x/(3*S)
  have H : (g*y-f*x)/(3*S)≤m*(g-f)/2 := by
    apply (div_le_iff₀ (show 0<3*S by positivity)).2
    rw [←hyy,←hxx] at *
    nlinarith only [hdiff]
  linarith only [H,show (g*y-f*x)/(3*S)=g*y/(3*S)-f*x/(3*S) by ring]

theorem determinant_upper3 (m x y z F0 : ℝ) (hm : 0≤m) (h : x+y+z=0)
    (hF0 : 0≤F0) (hF : F0≤x^2+y^2+z^2) (hM : x^2+y^2+z^2≤6*m^2)
    (hx : 0≤m+x) (hy : 0≤m+y) (hz : 0≤m+z) :
    (m+x)*(m+y)*(m+z)≤min (m^3) (detCapValue m F0) := by
  let F := x^2+y^2+z^2
  have h1 : (m+x)*(m+y)*(m+z)=m^3-m*F/2+x*y*z := by
    dsimp [F]
    linear_combination (m^2+(x+y+z)*m/2)*h
  have hup : (m+x)*(m+y)*(m+z)≤detCapValue m F := by
    rw [h1,detCapValue]
    have hh := cubic_deviation_upper x y z h
    nlinarith only [hh]
  have hAM : (m+x)*(m+y)*(m+z)≤m^3 := by
    apply hup.trans
    unfold detCapValue
    have hFn : 0≤F := by dsimp [F]; positivity
    have hs : 0<Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hs2 : (Real.sqrt 6)^2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
    have hFs : Real.sqrt F≤Real.sqrt 6*m := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hs.le hm)).mp
      rw [Real.sq_sqrt hFn,mul_pow,hs2]
      exact hM
    have hh : F*Real.sqrt F/(3*Real.sqrt 6)≤m*F/3 := by
      apply (div_le_iff₀ (by positivity : 0<3*Real.sqrt 6)).2
      have h := mul_le_mul_of_nonneg_left hFs hFn
      nlinarith only [h]
    nlinarith only [hh,mul_nonneg hm hFn]
  exact le_min hAM (hup.trans (detCap_antitone m F0 F hm hF0 hF hM))

#print axioms detCap_antitone
#print axioms determinant_upper3
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators
noncomputable section

theorem spectral_form_bounds (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian) (a b : ℝ)
    (h : ∀ z : Fin 3→ℝ, a*normSq3 z≤form3 M z ∧ form3 M z≤b*normSq3 z) (i : Fin 3) :
    hM.eigenvalues i ∈ Set.Icc a b := by
  let v : Fin 3→ℝ := ⇑(hM.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    have hi := hM.eigenvectorBasis.orthonormal.ne_zero i
    exact fun hv => hi (by ext j; exact congrFun hv j)
  have hn : 0 < normSq3 v := by
    obtain ⟨j,hj⟩ : ∃ j : Fin 3, v j ≠ 0 := by
      by_contra! h0
      exact hv (funext h0)
    exact (sq_pos_of_ne_zero hj).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j))
  have hEv : act3 M v = (hM.eigenvalues i) • v := hM.mulVec_eigenvectorBasis i
  have hh : form3 M v=(hM.eigenvalues i)*normSq3 v := by
    rw [form_action_eq,hEv]
    simp only [inner3,normSq3,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  obtain ⟨hl,hu⟩ := h v
  rw [hh] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hn,le_of_mul_le_mul_right hu hn⟩

theorem shape_spectrum (E : ℝ) (a t : Fin 3→ℝ) (hA : ∀ i, 0≤a i) (hS : (∑ i,a i)=E) (ht : ∀ i, |t i|≤a i/2) :
    let M := shapeModel E a t
    ∃ eig : Fin 3→ℝ, (∀ i, eig i∈Set.Icc (1-E) (1+E/2)) ∧ (∑ i,eig i)=3-E/2 ∧ M.det=∏ i, eig i := by
  let M := shapeModel E a t
  have hM : M.IsHermitian := by
    ext i j
    change Star.star (M j i)=M i j
    rw [star_trivial]
    exact shapeModel_symm E a t j i
  let eig := hM.eigenvalues
  refine ⟨eig, ?_, ?_, hM.det_eq_prod_eigenvalues⟩
  · exact spectral_form_bounds M hM (1-E) (1+E/2) (fun z => by
      change (1-E)*normSq3 z≤form3 (shapeModel E a t) z ∧ form3 (shapeModel E a t) z≤(1+E/2)*normSq3 z
      rw [form3_shape]
      exact quadratic_shape_bounds a t z E hA hS ht)
  · change (∑ i,hM.eigenvalues i)=3-E/2
    have tr : M.trace = ∑ i, hM.eigenvalues i := hM.trace_eq_sum_eigenvalues
    rw [← tr,Matrix.trace_fin_three]
    have h := hS
    simp only [Fin.sum_univ_three] at h
    simp [M,shapeModel]
    linarith only [h]

theorem actual_shape_det_lower (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hE : deficitSum p d ≤ 1) :
    (1-deficitSum p d)*(1+deficitSum p d/2) ≤ (gramShape p d).det := by
  let E := deficitSum p d
  let a := pairDeficit p d
  let t := offShape p d
  have ha i : 0≤a i := add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
  have he : 0≤E := by change 0≤deficitSum p d; rw [←deficit_sum_groups]; exact Finset.sum_nonneg fun i _ => ha i
  obtain ⟨eig,hl,hs,hdet⟩ := shape_spectrum E a t ha (deficit_sum_groups p d) (t_shape_abs p d hd hp)
  have h := determinant_lower3 E (eig 0) (eig 1) (eig 2) ⟨he,hE⟩ (hl 0) (hl 1) (hl 2)
    (by simpa only [Fin.sum_univ_three] using hs)
  rw [gram_eq_shapeModel p d hd,hdet,Fin.prod_univ_three]
  exact h

#print axioms actual_shape_det_lower
end
end OSP.PalCircumcontact
