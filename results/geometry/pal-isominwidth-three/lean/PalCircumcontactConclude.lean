import PalCircumcontactFinalScalar

namespace OSP.PalCircumcontact
open Finset Set
open scoped BigOperators
noncomputable section

private theorem faceCoeff_pos_of_small (e : ℝ) (he0 : 0≤e) (he1 : e≤39/100) :
    0<faceCoeff e := by
  unfold faceCoeff faceRoot
  have he2 := pow_le_pow_left₀ he0 he1 2
  exact div_pos (Real.sqrt_pos.mpr (by linarith only [he1,he2])) (by norm_num)

theorem conclude_published_circumcontact {K : Set Space} {d R : ℝ} {p : Fin 4→Space}
    {w : Fin 4→ℝ} (H : EntryData K d R p w) (V : ℝ) (q : Fin 4→ℝ) (h : Fin 3→ℝ)
    (hVeq : V=d^3*Real.sqrt ((gramShape p d).det)/(6*Real.sqrt 2))
    (hSupp : ∀ i,tetraFaceArea p i*q i=3*V*w i)
    (hh : ∀ i, h i∈Set.Ioc (0:ℝ) 1)
    (hSq : ∀ i, (h i)^2≤(d^2/2)*(1+pairDeficit p d i-deficitSum p d/2-
      (normSq3 (offShape p d)-(offShape p d i)^2)/(1+deficitSum p d/2)))
    (hPhys :
      (1-R)*(∑ i,tetraFaceArea p i)/3 +
      19*(1-R)/27*(∑ i,(posPart (1-R-q i))^2) +
      max ((V*(∑ i,edgeF (h i)))/3)
        (((V*(∑ i,edgeF (h i)))-V*(deficitSum p d)^3/(8*(1-deficitSum p d)^2))/2) ≤ volume3 K) :
    C569 ≤ volume3 K := by
  classical
  obtain ⟨t,b,f,W⟩ := certificate_witness_for_geometry H
  obtain ⟨i,j,hij,hbe⟩ := W.edge_exists
  let E := deficitSum p d
  let X := xi R d
  let a := tetraFaceArea p
  let A := d^2*areaMaxCoeff
  let A0 := d^2*faceCoeff E
  let A1 := d^2*faceCoeff (max 0 (E-b))
  let Vmin := d^3*volumeCoeffLower E
  let Vmax := d^3*volumeCoeffUpper E f
  let Hstar := d*stripWidthCoeff E t
  let I : Finset (Fin 4) := {i,j}
  have hd : 0<d := by linarith only [H.large_diam]
  have hVmin0 : 0≤Vmin := by unfold Vmin volumeCoeffLower; positivity
  have hVmin : Vmin≤V := by
    rw [hVeq]
    unfold Vmin volumeCoeffLower
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt W.det_lower) (by positivity)) (by positivity)
  have hVmax : V≤Vmax := by
    rw [hVeq]
    unfold Vmax volumeCoeffUpper
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt W.det_upper) (by positivity)) (by positivity)
  have hp (i j : Fin 4) : ‖p i-p j‖≤d := H.diam _ (H.contacts i).1 _ (H.contacts j).1
  obtain ⟨hAall,hSurface⟩ := tetra_face_metrics p d H.large_diam hp H.E_hi.le
  have hAA : ∀ i,0≤a i ∧ a i≤A := by
    intro i
    refine ⟨(by norm_num : (0:ℝ)≤47/100).trans (hAall i).1.le, ?_⟩
    unfold A areaMaxCoeff
    rw [show d^2*(Real.sqrt 3/4)=Real.sqrt 3*d^2/4 by ring]
    exact (hAall i).2.1
  have hStotal : 2*(A+A0)≤∑ i,a i := by
    have hc : 2*(A+A0)=d^2/4*(2*Real.sqrt 3+2*faceRoot E) := by
      unfold A A0 areaMaxCoeff faceCoeff
      ring
    rwa [hc]
  obtain ⟨hFbase,hFi,hFj⟩ := opposite_face_lower_bounds H i j b W.edge_nonneg hbe
  have hb_E : 0≤E-b := sub_nonneg.mpr W.edge_le_E
  have hb_main : max 0 (E-b)=E-b := max_eq_right hb_E
  have hA_i : A1≤a i := by
    unfold A1 faceCoeff
    rw [hb_main,show d^2*(faceRoot (E-b)/4)=d^2/4*faceRoot (E-b) by ring]
    exact hFi
  have hA_j : A1≤a j := by
    unfold A1 faceCoeff
    rw [hb_main,show d^2*(faceRoot (E-b)/4)=d^2/4*faceRoot (E-b) by ring]
    exact hFj
  have hA_base (k : Fin 4) : A0≤a k := by
    unfold A0 faceCoeff
    rw [show d^2*(faceRoot E/4)=d^2/4*faceRoot E by ring]
    exact hFbase k
  have hSA : 2*A1≤∑ k∈I,a k := by
    change _≤∑ k∈({i,j}:Finset (Fin 4)),a k
    rw [Finset.sum_pair hij]
    linarith only [hA_i,hA_j]
  have hSB : 2*A0≤∑ k∈Iᶜ,a k := by
    have hCardI : I.card=2 := by simp [I,hij]
    have hCard : Iᶜ.card=2 := by rw [Finset.card_compl,hCardI]; decide
    have h := Finset.sum_le_sum (s := Iᶜ) (fun k _ => hA_base k)
    simp only [Finset.sum_const,nsmul_eq_mul,hCard,Nat.cast_ofNat] at h
    exact h
  have hU : (∑ k∈I,w k)≤2*(1/4*(1+X))/(1+b) := by
    change (∑ k∈({i,j}:Finset (Fin 4)),w k)≤_
    rw [Finset.sum_pair hij]
    have hs := support_weight_pair_bound H i j b W.edge_nonneg hbe
    convert hs using 1 <;> ring
  have hA0 : 0<A0 := mul_pos (sq_pos_of_pos hd) (faceCoeff_pos_of_small _ H.E_lo H.E_hi.le)
  have hA1 : 0<A1 := by
    unfold A1
    rw [hb_main]
    exact mul_pos (sq_pos_of_pos hd) (faceCoeff_pos_of_small _ hb_E (by linarith only [W.edge_nonneg,H.E_hi]))
  obtain ⟨hRng,hrng,hhlo,hhhi⟩ := synthetic_shape_ranges H W
  have hHstar : Hstar≤1 := (mul_le_mul_of_nonneg_right H.small_diam.le (by unfold stripWidthCoeff; positivity)).trans hhhi
  have hMean : (∑ i,h i)/3≤Hstar :=
    mean_width_of_shape_bound d E t (pairDeficit p d) (offShape p d) h hd H.E_lo
      (deficit_sum_groups p d) (fun k => (hh k).1.le) W.t_valid hSq
  have hExplicit := physical_aggregate_to_exact_lower a q w h E X b (1-R) A A0 A1 Vmin Vmax V Hstar (volume3 K) I
    (sub_nonneg.mpr H.radius_lt_one.le) (by unfold A areaMaxCoeff; positivity) hAA
    (fun k => (H.contacts k).2.2.le) H.sum hSupp hVmin0 hVmin hVmax hStotal hA0 hA1 hSA hSB hU H.E_lo hh
    hHstar hMean hPhys
  have hR_eq := radius_coeff_actual H
  have hAct : syntheticLower d E X t b f≤volume3 K := by
    rw [←explicit_lower_scaling d E X t b f hd,←hR_eq]
    exact hExplicit
  have hSyn := synthetic_lower_decreasing d D569 E X t b f hd H.small_diam.le
      ⟨H.E_lo,H.E_hi.le⟩ ⟨H.xi_lo,H.xi_hi.le⟩ W.edge_nonneg W.edge_le_E hRng hrng hhlo hhhi
  have hcert : 569/2500 < syntheticLower D569 E X t b f := by
    rw [←lower_certificate_eval E X t b f ⟨H.E_lo,H.E_hi.le⟩ W.edge_nonneg W.edge_le_E]
    exact W.certificate
  exact hcert.le.trans (hSyn.trans hAct)

#print axioms conclude_published_circumcontact
end
end OSP.PalCircumcontact
