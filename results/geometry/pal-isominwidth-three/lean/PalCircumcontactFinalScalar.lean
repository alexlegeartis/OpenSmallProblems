import PalCircumcontactPhysicalToExplicit

namespace OSP.PalCircumcontact
open Set
open scoped BigOperators
noncomputable section

theorem radius_coeff_actual {K : Set Space} {d R : ℝ} {p : Fin 4→Space}
    {w : Fin 4→ℝ} (H : EntryData K d R p w) :
    R=d*radiusCoeff (xi R d) := by
  have hd : 0<d := by linarith only [H.large_diam]
  have hR : 0≤R := by
    obtain ⟨_,hD⟩ := D569_bounds
    have h := H.small_ball
    linarith only [hD,h]
  have hξ : (3-xi R d)/8=(R/d)^2 := by unfold xi; ring
  unfold radiusCoeff
  rw [hξ,Real.sqrt_sq (div_nonneg hR hd.le)]
  field_simp

theorem synthetic_shape_ranges {K : Set Space} {d R : ℝ} {p : Fin 4→Space}
    {w : Fin 4→ℝ} (H : EntryData K d R p w) {t b f : ℝ}
    (W : GeometryCertificateInputs p d R t b f) :
    let E := deficitSum p d
    let X := xi R d
    2/3≤d*radiusCoeff X ∧ 0≤1-D569*radiusCoeff X ∧
      1/2≤d*stripWidthCoeff E t ∧ D569*stripWidthCoeff E t≤1 := by
  let E := deficitSum p d
  let X := xi R d
  let r := radiusCoeff X
  let h := stripWidthCoeff E t
  have hd : 0<d := by linarith only [H.large_diam]
  have hD0 : 0<D569 := hd.trans H.small_diam
  obtain ⟨_,hDhi⟩ := D569_bounds
  have hD : D569 ≤ (6/5:ℝ) := hDhi.trans (by norm_num)
  have hE0 : 0≤E := H.E_lo
  have hE1 : E≤39/100 := H.E_hi.le
  have hX0 : 0≤X := H.xi_lo
  have hX1 : X≤3249/20000 := H.xi_hi.le
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hrS : r^2=(3-X)/8 := Real.sq_sqrt (by linarith only [hX1])
  have hrL : (7/12:ℝ)≤r := (sq_le_sq₀ (by norm_num) hr0).1 (by rw [hrS]; linarith only [hX1])
  have hrU : r≤(2/3:ℝ) := (sq_le_sq₀ hr0 (by norm_num)).1 (by rw [hrS]; linarith only [hX0])
  have hRL := mul_le_mul H.large_diam.le hrL (by norm_num : (0:ℝ)≤7/12) hd.le
  have hRU := mul_le_mul hD hrU hr0 (by norm_num : (0:ℝ)≤6/5)
  have ht0 : 0≤t := W.t_nonneg
  have htU : t≤1/25 := by
    have hp (i j : Fin 4) : ‖p i-p j‖≤d := H.diam _ (H.contacts i).1 _ (H.contacts j).1
    have h := normSq3_off_bound p d hd hp
    have hsq := pow_le_pow_left₀ hE0 hE1 2
    linarith only [W.t_valid,h,hsq]
  let rad := 1-E/6-2*t/(3*(1+E/2))
  have hpos : 0<3*(1+E/2) := by positivity
  have hquot0 : 0≤2*t/(3*(1+E/2)) := by positivity
  have hquotU : 2*t/(3*(1+E/2))≤2/75 := by
    apply (div_le_iff₀ hpos).2
    linarith only [htU,hE0]
  have hrad0 : 9/10≤rad := by dsimp [rad]; linarith only [hquotU,hE1]
  have hrad1 : rad≤1 := by dsimp [rad]; linarith only [hquot0,hE0]
  have hh0 : 0≤h := by unfold h stripWidthCoeff; positivity
  have hhS : h^2=rad/2 := by
    unfold h stripWidthCoeff
    change (Real.sqrt rad/Real.sqrt 2)^2=rad/2
    rw [div_pow,Real.sq_sqrt (by linarith only [hrad0]),Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hhL : (3/5:ℝ)≤h := (sq_le_sq₀ (by norm_num) hh0).1 (by rw [hhS]; linarith only [hrad0])
  have hhU : h≤(3/4:ℝ) := (sq_le_sq₀ hh0 (by norm_num)).1 (by rw [hhS]; linarith only [hrad1])
  have hL := mul_le_mul H.large_diam.le hhL (by norm_num : (0:ℝ)≤3/5) hd.le
  have hU := mul_le_mul hD hhU hh0 (by norm_num : (0:ℝ)≤6/5)
  exact ⟨by linarith only [hRL],by linarith only [hRU],by linarith only [hL],by linarith only [hU]⟩

theorem mean_width_of_shape_bound (D E t : ℝ) (a v h : Fin 3→ℝ)
    (hD : 0<D) (hE : 0≤E)
    (ha : (∑ i,a i)=E) (hn : ∀ i,0≤h i)
    (ht : t≤normSq3 v)
    (hh : ∀ i, (h i)^2≤(D^2/2)*(1+a i-E/2-(normSq3 v-(v i)^2)/(1+E/2))) :
    (∑ i,h i)/3≤D*stripWidthCoeff E t := by
  let L := 1+E/2
  let V := normSq3 v
  have hL : 0<L := by unfold L; positivity
  have H (i : Fin 3) : (h i)^2≤(D^2/2)*(1+a i-E/2-(V-(v i)^2)/L) := hh i
  have hSum0 := add_le_add (add_le_add (H 0) (H 1)) (H 2)
  have hV : (v 0)^2+(v 1)^2+(v 2)^2=V := by simp [V,normSq3,Fin.sum_univ_three]
  have ha' : a 0+a 1+a 2=E := by simpa only [Fin.sum_univ_three] using ha
  have hSum1 : (h 0)^2+(h 1)^2+(h 2)^2≤
      (3*D^2/2)*(1-E/6-2*V/(3*L)) := by
    apply hSum0.trans_eq
    field_simp
    linear_combination 12*L*ha'+12*hV
  have hmono : 2*t/(3*L)≤2*V/(3*L) := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
  let rad := 1-E/6-2*t/(3*L)
  have hSum2 : (h 0)^2+(h 1)^2+(h 2)^2≤(3*D^2/2)*rad :=
    hSum1.trans (mul_le_mul_of_nonneg_left (by dsimp [rad]; linarith only [hmono]) (by positivity))
  have hfac : 0<3*D^2/2 := by positivity
  have hrad : 0≤rad := by
    by_contra! bad
    have hh0 := mul_neg_of_pos_of_neg hfac bad
    linarith only [hSum2,hh0,sq_nonneg (h 0),sq_nonneg (h 1),sq_nonneg (h 2)]
  have hC := cauchy3 (fun _ => (1:ℝ)) h
  simp [inner3,normSq3,Fin.sum_univ_three] at hC
  have hM0 : 0≤(∑ i,h i)/3 := div_nonneg (Finset.sum_nonneg (fun i _ => hn i)) (by norm_num)
  have hK0 : 0≤D*stripWidthCoeff E t := by unfold stripWidthCoeff; positivity
  apply (sq_le_sq₀ hM0 hK0).1
  unfold stripWidthCoeff
  change ((∑ i,h i)/3)^2≤(D*(Real.sqrt rad/Real.sqrt 2))^2
  rw [mul_pow,div_pow (Real.sqrt rad) (Real.sqrt 2),Real.sq_sqrt hrad,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  simp only [Fin.sum_univ_three]
  nlinarith only [hC,hSum2]

#print axioms synthetic_shape_ranges
#print axioms mean_width_of_shape_bound
end
end OSP.PalCircumcontact
