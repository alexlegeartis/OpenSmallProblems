import PalCircumcontactGeometry
import Mathlib.Tactic

namespace OSP.PalCircumcontact
open scoped RealInnerProductSpace BigOperators
noncomputable section

def sqrtGramFaceArea (x y z : Space) : ℝ :=
  Real.sqrt (‖y-x‖^2 * ‖z-x‖^2 - ⟪y-x,z-x⟫ ^ 2) / 2

theorem sqrtGramFaceArea_nonneg (x y z : Space) : 0 ≤ sqrtGramFaceArea x y z := by
  unfold sqrtGramFaceArea
  positivity

theorem face_area_sq_heron (x y z : Space) :
    16 * sqrtGramFaceArea x y z ^ 2 =
      2 * (‖y-x‖^2 * ‖z-x‖^2 + ‖y-x‖^2 * ‖y-z‖^2 + ‖z-x‖^2 * ‖y-z‖^2)
      - (‖y-x‖^4 + ‖z-x‖^4 + ‖y-z‖^4) := by
  let v := y-x
  let w := z-x
  have hh : |⟪v,w⟫| ≤ ‖v‖*‖w‖ := by
    simpa using norm_inner_le_norm (𝕜 := ℝ) v w
  have hg : 0 ≤ ‖v‖^2*‖w‖^2-⟪v,w⟫^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤‖v‖*‖w‖)).2 hh
    rw [sq_abs, mul_pow] at h
    exact sub_nonneg.mpr h
  have hvw : y-z = v-w := by dsimp [v,w]; abel
  unfold sqrtGramFaceArea
  change 16 * (Real.sqrt (‖v‖^2*‖w‖^2-⟪v,w⟫^2)/2)^2 = _
  rw [hvw]
  change _ = 2 * (‖v‖^2*‖w‖^2+‖v‖^2*‖v-w‖^2+‖w‖^2*‖v-w‖^2)
    - (‖v‖^4+‖w‖^4+‖v-w‖^4)
  have he : ‖v-w‖^4 = (‖v-w‖^2)^2 := by ring
  rw [he,div_pow, Real.sq_sqrt hg, norm_sub_sq_real v w]
  ring

def trianglePerimeter (x y z : Space) : ℝ := ‖y-x‖ + ‖z-x‖ + ‖y-z‖

private theorem amgm3_on_min (a b c : ℝ) (hc : 0≤c) (hca : c≤a) (hcb : c≤b) :
    27*a*b*c ≤ (a+b+c)^3 := by
  let u := a-c
  let v := b-c
  have hu : 0≤u := sub_nonneg.mpr hca
  have hv : 0≤v := sub_nonneg.mpr hcb
  have he : (a+b+c)^3-27*a*b*c = (u+v)^3+9*c*((u-v)^2+u*v) := by
    dsimp [u,v]
    ring
  have hh : 0≤(u+v)^3+9*c*((u-v)^2+u*v) := by positivity
  linarith

private theorem amgm3_polynomial (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  by_cases hab : a≤b
  · by_cases hac : a≤c
    · convert amgm3_on_min b c a ha hab hac using 1 <;> ring
    · exact amgm3_on_min a b c hc (le_of_not_ge hac) ((le_of_not_ge hac).trans hab)
  · have hba := le_of_not_ge hab
    by_cases hbc : b≤c
    · convert amgm3_on_min a c b hb hba hbc using 1 <;> ring
    · exact amgm3_on_min a b c hc ((le_of_not_ge hbc).trans hba) (le_of_not_ge hbc)

theorem face_perimeter_isoperimetric (x y z : Space) :
    Real.sqrt (12*Real.sqrt 3*sqrtGramFaceArea x y z) ≤ trianglePerimeter x y z := by
  let a := ‖y-x‖
  let b := ‖z-x‖
  let c := ‖y-z‖
  let s := (a+b+c)/2
  let A := sqrtGramFaceArea x y z
  let P := trianglePerimeter x y z
  have hs : 0≤s := by dsimp [s,a,b,c]; positivity
  have hp : 0≤P := by unfold P trianglePerimeter; positivity
  have hA : 0≤A := sqrtGramFaceArea_nonneg x y z
  have h1 : a≤b+c := by
    dsimp [a,b,c]
    simpa only [dist_eq_norm,add_comm] using dist_triangle y z x
  have h2 : b≤a+c := by
    dsimp [a,b,c]
    simpa only [dist_eq_norm, norm_sub_rev z y, add_comm] using dist_triangle z y x
  have h3 : c≤a+b := by
    dsimp [a,b,c]
    simpa only [dist_eq_norm, norm_sub_rev x z] using dist_triangle y x z
  have hpoly := amgm3_polynomial (s-a) (s-b) (s-c)
    (by dsimp [s]; linarith only [h1]) (by dsimp [s]; linarith only [h2]) (by dsimp [s]; linarith only [h3])
  have hsum : s-a+(s-b)+(s-c)=s := by dsimp [s]; ring
  rw [hsum] at hpoly
  have hsq : A^2=s*(s-a)*(s-b)*(s-c) := by
    have hh := face_area_sq_heron x y z
    change 16*A^2 = 2*(a^2*b^2+a^2*c^2+b^2*c^2)-(a^4+b^4+c^4) at hh
    linear_combination (norm := (dsimp [s]; ring)) hh/16
  have hm := mul_le_mul_of_nonneg_left hpoly hs
  have hmax : 27*A^2 ≤ s^4 := by rw [hsq]; linarith only [hm]
  have hrt : Real.sqrt (3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hPow : (12*Real.sqrt 3*A)^2 = 432*A^2 := by
    calc
      _ = 144*Real.sqrt (3:ℝ)^2*A^2 := by ring
      _ = _ := by rw [hrt]; ring
  have hP : P^2=4*s^2 := by unfold P trianglePerimeter s a b c; ring
  have hrad : 0≤12*Real.sqrt 3*A := by positivity
  change Real.sqrt (12*Real.sqrt 3*A)≤P
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hp).1
  rw [Real.sq_sqrt hrad]
  apply (sq_le_sq₀ hrad (sq_nonneg P)).1
  rw [hPow,hP]
  nlinarith only [hmax]

def faceRoot (z : ℝ) : ℝ := Real.sqrt (3-2*z-z^2)

theorem face_area_lower_deficits (x y z : Space) (d e₁ e₂ e₃ : ℝ)
    (hd : 0≤d) (h₁ : 0≤e₁) (h₂ : 0≤e₂) (h₃ : 0≤e₃)
    (ha : ‖y-x‖^2=d^2*(1-e₁)) (hb : ‖z-x‖^2=d^2*(1-e₂)) (hc : ‖y-z‖^2=d^2*(1-e₃))
    (hE : e₁+e₂+e₃≤39/100) :
    d^2/4 * faceRoot (e₁+e₂+e₃) ≤ sqrtGramFaceArea x y z := by
  let S := e₁+e₂+e₃
  have hs : 0≤S := by dsimp [S]; positivity
  have hs0 : 0≤3-2*S-S^2 := by
    have heu : S≤(39/100:ℝ) := hE
    have hsq := pow_le_pow_left₀ hs heu 2
    linarith only [heu,hsq]
  have h₄ : ‖y-x‖^4=(‖y-x‖^2)^2 := by ring
  have h₅ : ‖z-x‖^4=(‖z-x‖^2)^2 := by ring
  have h₆ : ‖y-z‖^4=(‖y-z‖^2)^2 := by ring
  have hh := face_area_sq_heron x y z
  rw [h₄,h₅,h₆,ha,hb,hc] at hh
  have hp : 0≤e₁*e₂+e₁*e₃+e₂*e₃ := by positivity
  have hprod := mul_nonneg (pow_nonneg hd 4) hp
  have hre : (d^2/4 * faceRoot S)^2=d^4/16*(3-2*S-S^2) := by
    unfold faceRoot
    rw [mul_pow,Real.sq_sqrt hs0]
    ring
  change d^2/4*faceRoot S ≤ _
  apply (sq_le_sq₀ (by unfold faceRoot; positivity) (sqrtGramFaceArea_nonneg _ _ _)).1
  rw [hre]
  dsimp [S]
  linarith only [hh, hprod] 

theorem face_area_of_diameter_le (x y z : Space) (d : ℝ) (hd : 0≤d)
    (ha : ‖y-x‖≤d) (hb : ‖z-x‖≤d) (hc : ‖y-z‖≤d) :
    sqrtGramFaceArea x y z ≤ Real.sqrt 3*d^2/4 := by
  have h := face_perimeter_isoperimetric x y z
  have hp : trianglePerimeter x y z ≤ 3*d := by unfold trianglePerimeter; linarith only [ha,hb,hc]
  have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤3*d)).2 (h.trans hp)
  rw [Real.sq_sqrt (by have := sqrtGramFaceArea_nonneg x y z; positivity)] at hh
  have hs : 0 < Real.sqrt (3:ℝ) := by positivity
  have hsq : Real.sqrt (3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hh hs.le
  nlinarith only [hm,hsq,
    show (12*Real.sqrt 3*sqrtGramFaceArea x y z)*Real.sqrt 3 =
      36*sqrtGramFaceArea x y z by
      rw [show (12*Real.sqrt 3*sqrtGramFaceArea x y z)*Real.sqrt 3 =
        12*(Real.sqrt 3)^2*sqrtGramFaceArea x y z by ring, hsq]; ring]

theorem face_area_strict_min (x y z : Space) (d e₁ e₂ e₃ : ℝ)
    (hd : 23/20 < d) (h₁ : 0≤e₁) (h₂ : 0≤e₂) (h₃ : 0≤e₃)
    (ha : ‖y-x‖^2=d^2*(1-e₁)) (hb : ‖z-x‖^2=d^2*(1-e₂))
    (hc : ‖y-z‖^2=d^2*(1-e₃)) (hE : e₁+e₂+e₃≤39/100) :
    47/100 < sqrtGramFaceArea x y z := by
  have hd0 : 0≤d := by linarith only [hd]
  have h := face_area_lower_deficits x y z d e₁ e₂ e₃ hd0 h₁ h₂ h₃ ha hb hc hE
  let S := e₁+e₂+e₃
  have hs : 0≤S := by dsimp [S]; positivity
  have hsq := pow_le_pow_left₀ hs hE 2
  have hroot : (143/100:ℝ)≤faceRoot S := by
    unfold faceRoot
    have hS0 : 0≤3-2*S-S^2 := by linarith only [hE,hsq]
    exact (Real.le_sqrt (by norm_num : (0:ℝ)≤143/100) hS0).2 (by linarith only [hE,hsq])
  have hd2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤23/20) hd.le 2
  have hval : (23/20:ℝ)^2/4*(143/100)≤d^2/4*faceRoot S :=
    mul_le_mul (by linarith only [hd2]) hroot (by norm_num) (by positivity)
  exact (show (47/100:ℝ)<(23/20)^2/4*(143/100) by norm_num).trans_le (hval.trans h)

theorem face_root_chord (E s : ℝ) (hE : 0<E) (hE1 : E≤39/100) (hs : 0≤s) (hsE : s≤E) :
    (1-s/E)*Real.sqrt 3 + (s/E)*faceRoot E ≤ faceRoot s := by
  let t := s/E
  have ht : 0≤t := div_nonneg hs hE.le
  have ht1 : t≤1 := (div_le_one hE).2 hsE
  have htE : t*E=s := div_mul_cancel₀ s hE.ne'
  have hE2 := pow_le_pow_left₀ hE.le hE1 2
  have hS2 := pow_le_pow_left₀ hs (hsE.trans hE1) 2
  have hEp : 0≤3-2*E-E^2 := by linarith only [hE1,hE2]
  have hSp : 0≤3-2*s-s^2 := by linarith only [hsE.trans hE1,hS2]
  let a := Real.sqrt (3:ℝ)
  let b := faceRoot E
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  let m := (1-t)*a+t*b
  have hm : 0≤m := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha) (mul_nonneg ht hb)
  have hsqDiff : 0≤t*(1-t)*(a-b)^2 := by positivity
  have hlin : m^2≤(1-t)*a^2+t*b^2 := by nlinarith only [hsqDiff, show m=(1-t)*a+t*b from rfl]
  have he : (1-t)*a^2+t*b^2=3-2*s-s^2-t*(1-t)*E^2 := by
    have ha2 : a^2=3 := Real.sq_sqrt (by norm_num)
    have hb2 : b^2=3-2*E-E^2 := Real.sq_sqrt hEp
    rw [ha2,hb2,←htE]
    ring
  have ht2 : 0≤t*(1-t)*E^2 := by positivity
  have hbound : m^2≤3-2*s-s^2 := by linarith only [hlin,he,ht2]
  exact (sq_le_sq₀ hm (Real.sqrt_nonneg _)).1 (by rwa [Real.sq_sqrt hSp])

theorem surface_root_sum (E : ℝ) (hE : 0≤E) (hE1 : E≤39/100)
    (s : Fin 4 → ℝ) (hs : ∀ i, 0≤s i) (hsE : ∀ i, s i≤E)
    (hSum : (∑ i,s i)=2*E) :
    2*Real.sqrt 3+2*faceRoot E ≤ ∑ i,faceRoot (s i) := by
  rcases hE.eq_or_lt with hzero | hpos
  · have he : s=fun _ => 0 := funext (fun i => le_antisymm (by simpa [←hzero] using hsE i) (hs i))
    rw [he,←hzero]
    simp [faceRoot]
    nlinarith
  · have H := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => face_root_chord E (s i) hpos hE1 (hs i) (hsE i))
    rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,Finset.sum_sub_distrib,
      ←Finset.sum_div,hSum] at H
    have htwo : 2*E/E=2 := mul_div_cancel_right₀ _ hpos.ne'
    rw [htwo] at H
    norm_num at H
    linarith only [H]

def tetraFaceArea (p : Fin 4 → Space) (i : Fin 4) : ℝ :=
  sqrtGramFaceArea (p (i+1)) (p (i+2)) (p (i+3))

def tetraFacePerimeter (p : Fin 4 → Space) (i : Fin 4) : ℝ :=
  trianglePerimeter (p (i+1)) (p (i+2)) (p (i+3))

def tetraFaceDeficit (p : Fin 4 → Space) (d : ℝ) (i : Fin 4) : ℝ :=
  deficit p d (i+1) (i+2) + deficit p d (i+1) (i+3) + deficit p d (i+2) (i+3)

theorem deficit_sum_six (p : Fin 4 → Space) (d : ℝ) :
    deficitSum p d =
      deficit p d 0 1 + deficit p d 0 2 + deficit p d 0 3 + deficit p d 1 2 + deficit p d 1 3 + deficit p d 2 3 := by
  simp only [deficitSum, Fin.sum_univ_four, deficit_symm p d (1:Fin 4) 0, deficit_symm p d (2:Fin 4) 0,
      deficit_symm p d (3:Fin 4) 0, deficit_symm p d (2:Fin 4) 1, deficit_symm p d (3:Fin 4) 1,
      deficit_symm p d (3:Fin 4) 2, show ∀ j, deficit p d j j=0 from fun j => if_pos rfl]
  ring

theorem face_deficit_partition (p : Fin 4 → Space) (d : ℝ) (i : Fin 4) :
    tetraFaceDeficit p d i + (∑ j,deficit p d i j) = deficitSum p d := by
  rw [deficit_sum_six]
  fin_cases i
  · rw [Fin.sum_univ_four]
    change (deficit p d 1 2+deficit p d 1 3+deficit p d 2 3)+(deficit p d 0 0+deficit p d 0 1+deficit p d 0 2+deficit p d 0 3) = deficit p d 0 1 + deficit p d 0 2 + deficit p d 0 3 + deficit p d 1 2 + deficit p d 1 3 + deficit p d 2 3
    simp only [deficit_symm p d (1:Fin 4) 0,deficit_symm p d (2:Fin 4) 0,
      deficit_symm p d (3:Fin 4) 0,deficit_symm p d (2:Fin 4) 1,deficit_symm p d (3:Fin 4) 1,
      deficit_symm p d (3:Fin 4) 2,show ∀ j, deficit p d j j=0 from fun j => if_pos rfl] <;> ring
  · rw [Fin.sum_univ_four]
    change (deficit p d 2 3+deficit p d 2 0+deficit p d 3 0)+(deficit p d 1 0+deficit p d 1 1+deficit p d 1 2+deficit p d 1 3) = deficit p d 0 1 + deficit p d 0 2 + deficit p d 0 3 + deficit p d 1 2 + deficit p d 1 3 + deficit p d 2 3
    simp only [deficit_symm p d (1:Fin 4) 0,deficit_symm p d (2:Fin 4) 0,
      deficit_symm p d (3:Fin 4) 0,deficit_symm p d (2:Fin 4) 1,deficit_symm p d (3:Fin 4) 1,
      deficit_symm p d (3:Fin 4) 2,show ∀ j, deficit p d j j=0 from fun j => if_pos rfl] <;> ring
  · rw [Fin.sum_univ_four]
    change (deficit p d 3 0+deficit p d 3 1+deficit p d 0 1)+(deficit p d 2 0+deficit p d 2 1+deficit p d 2 2+deficit p d 2 3) = deficit p d 0 1 + deficit p d 0 2 + deficit p d 0 3 + deficit p d 1 2 + deficit p d 1 3 + deficit p d 2 3
    simp only [deficit_symm p d (1:Fin 4) 0,deficit_symm p d (2:Fin 4) 0,
      deficit_symm p d (3:Fin 4) 0,deficit_symm p d (2:Fin 4) 1,deficit_symm p d (3:Fin 4) 1,
      deficit_symm p d (3:Fin 4) 2,show ∀ j, deficit p d j j=0 from fun j => if_pos rfl] <;> ring
  · rw [Fin.sum_univ_four]
    change (deficit p d 0 1+deficit p d 0 2+deficit p d 1 2)+(deficit p d 3 0+deficit p d 3 1+deficit p d 3 2+deficit p d 3 3) = deficit p d 0 1 + deficit p d 0 2 + deficit p d 0 3 + deficit p d 1 2 + deficit p d 1 3 + deficit p d 2 3
    simp only [deficit_symm p d (1:Fin 4) 0,deficit_symm p d (2:Fin 4) 0,
      deficit_symm p d (3:Fin 4) 0,deficit_symm p d (2:Fin 4) 1,deficit_symm p d (3:Fin 4) 1,
      deficit_symm p d (3:Fin 4) 2,show ∀ j, deficit p d j j=0 from fun j => if_pos rfl] <;> ring

theorem face_deficit_total (p : Fin 4 → Space) (d : ℝ) :
    (∑ i,tetraFaceDeficit p d i) = 2*deficitSum p d := by
  rw [Fin.sum_univ_four, deficit_sum_six]
  change (deficit p d 1 2+deficit p d 1 3+deficit p d 2 3)+(deficit p d 2 3+deficit p d 2 0+deficit p d 3 0)+(deficit p d 3 0+deficit p d 3 1+deficit p d 0 1)+(deficit p d 0 1+deficit p d 0 2+deficit p d 1 2) = 2*(deficit p d 0 1 + deficit p d 0 2 + deficit p d 0 3 + deficit p d 1 2 + deficit p d 1 3 + deficit p d 2 3)
  simp only [deficit_symm p d (1:Fin 4) 0,deficit_symm p d (2:Fin 4) 0,
      deficit_symm p d (3:Fin 4) 0,deficit_symm p d (2:Fin 4) 1,deficit_symm p d (3:Fin 4) 1,
      deficit_symm p d (3:Fin 4) 2,show ∀ j, deficit p d j j=0 from fun j => if_pos rfl] <;> ring

theorem deficit_eq_from_edge (p : Fin 4 → Space) (d : ℝ) (hd : 0<d)
    (i j : Fin 4) (hij : i≠j) :
    ‖p i-p j‖^2 = d^2*(1-deficit p d i j) := by
  unfold deficit
  rw [if_neg hij,show 1 - (1-‖p i-p j‖^2/d^2)=‖p i-p j‖^2/d^2 by ring]
  field_simp

theorem tetra_face_metrics (p : Fin 4 → Space) (d : ℝ) (hd : 23/20<d)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hE : deficitSum p d≤39/100) :
    let E := deficitSum p d
    ((∀ i, 47/100<tetraFaceArea p i ∧ tetraFaceArea p i≤Real.sqrt 3*d^2/4 ∧
      Real.sqrt (12*Real.sqrt 3*tetraFaceArea p i)≤tetraFacePerimeter p i) ∧
    d^2/4*(2*Real.sqrt 3+2*faceRoot E)≤∑ i,tetraFaceArea p i) := by
  have hd0 : 0<d := by linarith only [hd]
  have hp0 := deficit_nonneg p d hd0 hp
  have hZ (i : Fin 4) : 0≤tetraFaceDeficit p d i := by
    unfold tetraFaceDeficit
    exact add_nonneg (add_nonneg (hp0 _ _) (hp0 _ _)) (hp0 _ _)
  have hZE (i : Fin 4) : tetraFaceDeficit p d i≤deficitSum p d := by
    rw [←face_deficit_partition p d i]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hp0 _ _)
  have hEZ : 0≤deficitSum p d := (hZ 0).trans (hZE 0)
  have hLen (i : Fin 4) :
      ‖p (i+2)-p (i+1)‖^2 = d^2*(1-deficit p d (i+1) (i+2)) ∧
      ‖p (i+3)-p (i+1)‖^2 = d^2*(1-deficit p d (i+1) (i+3)) ∧
      ‖p (i+2)-p (i+3)‖^2 = d^2*(1-deficit p d (i+2) (i+3)) := by
    refine ⟨?_,?_,?_⟩
    · rw [norm_sub_rev]
      exact deficit_eq_from_edge p d hd0 _ _ (by fin_cases i <;> decide)
    · rw [norm_sub_rev]
      exact deficit_eq_from_edge p d hd0 _ _ (by fin_cases i <;> decide)
    · exact deficit_eq_from_edge p d hd0 _ _ (by fin_cases i <;> decide)
  have hEach (i : Fin 4) : d^2/4*faceRoot (tetraFaceDeficit p d i)≤tetraFaceArea p i := by
    obtain ⟨h₁,h₂,h₃⟩ := hLen i
    exact face_area_lower_deficits _ _ _ d _ _ _ hd0.le
      (hp0 _ _) (hp0 _ _) (hp0 _ _) h₁ h₂ h₃ ((hZE i).trans hE)
  constructor
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := hLen i
    exact ⟨face_area_strict_min _ _ _ d _ _ _ hd (hp0 _ _) (hp0 _ _) (hp0 _ _)
        h₁ h₂ h₃ ((hZE i).trans hE),
      face_area_of_diameter_le _ _ _ d hd0.le (hp _ _) (hp _ _) (hp _ _),
      face_perimeter_isoperimetric _ _ _⟩
  · have ht := surface_root_sum (deficitSum p d) hEZ hE
        (tetraFaceDeficit p d) hZ hZE (face_deficit_total p d)
    have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hEach i)
    rw [←Finset.mul_sum] at hsum
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hsum

#print axioms tetra_face_metrics
#print axioms face_area_sq_heron
#print axioms face_perimeter_isoperimetric
#print axioms face_area_lower_deficits
#print axioms face_area_strict_min
#print axioms surface_root_sum

end
end OSP.PalCircumcontact
