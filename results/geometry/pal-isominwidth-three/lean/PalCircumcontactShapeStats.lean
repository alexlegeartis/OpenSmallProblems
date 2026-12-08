import PalCircumcontactDeterminant
import PalCircumcontactCert

namespace OSP.PalCircumcontact
open Set Matrix Finset Expr
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem shape_T_bound_of_gate (E X T t : ℝ)
    (hE : E<1) (hT : 0≤T)
    (h₁ : E/(2+E)≤X) (h₂ : X≤E/2)
    (h₃ : (1-E)*(E/2-X)≤T)
    (h₄ : (1-E)*(E^2-4*T)/(2+E)^2≤X-E/(2+E))
    (hE0 : 0≤E)
    (h : t≤evalReal (realInputs E X 0 0 0) shapeT) : t≤T := by
  have hn : 0<1-E := sub_pos.mpr hE
  have hs : 0<(2+E)^2 := by positivity
  have hm := (div_le_iff₀ hs).1 h₄
  have hv : E^2/4-(2+E)^2*(X-E/(2+E))/(4*(1-E))≤T := by
    apply (sub_le_iff_le_add).2
    have ht := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hn)).2
      (show (E^2/4-T)*(4*(1-E))≤(2+E)^2*(X-E/(2+E)) by nlinarith only [hm])
    linarith only [ht]
  have hh : evalReal (realInputs E X 0 0 0) shapeT =
      max 0 (max ((1-E)*(E/2-X)) (E^2/4-(2+E)^2*(X-E/(2+E))/(4*(1-E)))) := by
    simp only [shapeT,xiLo,xiHi,Eparam,Xparam,positive,hiMax,minus,times,plus,quot,square,ee,scale,
      evalReal,realInputs]
    norm_num
    have hh1 := sub_nonneg.mpr h₂
    have hh2 := sub_nonneg.mpr h₁
    conv in (1 / 2 * E) => rw [show 1 / 2 * E = E/2 by ring]
    rw [max_eq_right hh1,max_eq_right hh2]
    congr 2 <;> ring
  exact h.trans (hh ▸ max_le hT (max_le h₃ hv))

theorem shape_F_bound_of_witness (E X t p f F : ℝ) (hF : 0≤F) (h : 6*t-E^2/3≤F)
    (hw : f≤evalReal (realInputs E X t p 0) shapeF) : f≤F := by
  apply hw.trans
  have he : evalReal (realInputs E X t p 0) shapeF = max 0 (6*t-E^2/3) := by
    simp only [shapeF,positive,minus,scale,square,evalReal,Tparam,Eparam,realInputs]
    norm_num
    congr 1
    ring
  rw [he]
  exact max_le hF h

theorem witness_edge_deficit (p : Fin 4 → Space) (d b t : ℝ) (hd : 0<d)
    (hp : ∀ i j, ‖p i-p j‖≤d)
    (hb : b≤deficitSum p d) (hb' : deficitSum p d*b≤4*t)
    (ht : t≤normSq3 (offShape p d)) :
    ∃ i j : Fin 4, i≠j ∧ b≤deficit p d i j := by
  let E := deficitSum p d
  let v := offShape p d
  have hE : 0≤E := by
    change 0≤(∑ i, ∑ j, deficit p d i j)/2
    exact div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => deficit_nonneg p d hd hp i j))) (by norm_num)
  by_cases hE0 : E=0
  · exact ⟨0,1,by decide,(hb.trans_eq hE0).trans (deficit_nonneg p d hd hp _ _)⟩
  have hEp : 0<E := lt_of_le_of_ne hE (Ne.symm hE0)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |v i|) (by simp)
  let m := |v i|
  have hm : 0≤m := abs_nonneg _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j hj => t_shape_abs p d hd hp j)
  rw [←Finset.sum_div,deficit_sum_groups] at hsum
  have hsq : ∑ j,(v j)^2 ≤ ∑ j,m*|v j| := by
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_right (hi j hj) (abs_nonneg (v j))
    rw [←pow_two,sq_abs] at h
    exact h
  rw [←Finset.mul_sum] at hsq
  have hb'' : E*b≤4*normSq3 v := hb'.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hmean : normSq3 v≤m*(E/2) := hsq.trans (mul_le_mul_of_nonneg_left hsum hm)
  have hpmax : b≤2*m := by
    apply (le_of_mul_le_mul_left ?_ hEp)
    nlinarith only [hb'',hmean]
  have h1 := deficit_nonneg p d hd hp (ePairPlus i).1 (ePairPlus i).2
  have h2 := deficit_nonneg p d hd hp (ePairMinus i).1 (ePairMinus i).2
  have hn1 : (ePairPlus i).1 ≠ (ePairPlus i).2 := by fin_cases i <;> decide
  have hn2 : (ePairMinus i).1 ≠ (ePairMinus i).2 := by fin_cases i <;> decide
  dsimp [m,v,offShape,rawError1,rawError2] at hpmax
  by_cases H : 0≤(deficit p d (ePairMinus i).1 (ePairMinus i).2 -
        deficit p d (ePairPlus i).1 (ePairPlus i).2)/2
  · rw [abs_of_nonneg H] at hpmax
    exact ⟨_,_,hn2,by linarith only [hpmax,h1]⟩
  · rw [abs_of_neg (lt_of_not_ge H)] at hpmax
    exact ⟨_,_,hn1,by linarith only [hpmax,h2]⟩

theorem shape_F_of_entries (E : ℝ) (a t : Fin 3→ℝ)
    (hA : ∀ i, 0≤a i) (ht : ∀ i, |t i|≤a i/2) (hS : (∑ i,a i)=E) :
    6*normSq3 t-E^2/3 ≤ (∑ i,(a i-E/3)^2)+2*normSq3 t := by
  have hterm (i : Fin 3) : 4*(t i)^2≤(a i)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (t i)) (ht i) 2
    rw [sq_abs] at h
    nlinarith only [h]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hterm i)
  rw [←Finset.mul_sum] at h
  change 4*normSq3 t ≤ ∑ i,(a i)^2 at h
  have he : (∑ i,(a i-E/3)^2) = (∑ i,(a i)^2)-E^2/3 := by
    simp only [Fin.sum_univ_three] at hS ⊢
    linear_combination -(2*E/3)*hS
  rw [he]
  linarith only [h]

theorem shape_hermitian (E : ℝ) (a t : Fin 3→ℝ) : (shapeModel E a t).IsHermitian := by
  ext i j
  change Star.star (shapeModel E a t j i)=shapeModel E a t i j
  rw [star_trivial]
  exact shapeModel_symm E a t j i

theorem eig_square_trace (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian) :
    ∑ j,(hM.eigenvalues j)^2 = (M*M).trace := by
  let U := Star.star hM.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix (Fin 3) (Fin 3) ℝ) U
  have hF : F M = Matrix.diagonal hM.eigenvalues := hM.conjStarAlgAut_star_eigenvectorUnitary
  have tr (D : Matrix (Fin 3) (Fin 3) ℝ) : (F D).trace = D.trace := by
    dsimp [F]
    rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  rw [← tr (M*M),map_mul,hF,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp only [pow_two]

theorem shape_trace_sq_formula (E : ℝ) (a t : Fin 3→ℝ) :
    ((shapeModel E a t)*(shapeModel E a t)).trace =
      (∑ i,(1+a i-E/2)^2)+2*normSq3 t := by
  rw [Matrix.trace_fin_three]
  simp only [Matrix.mul_apply,Fin.sum_univ_three,normSq3]
  change ((1+a 0-E/2)*(1+a 0-E/2) + t 2*t 2 + t 1*t 1) +
      (t 2*t 2 + (1+a 1-E/2)*(1+a 1-E/2) + t 0*t 0) +
      (t 1*t 1 + t 0*t 0 + (1+a 2-E/2)*(1+a 2-E/2)) =
      ((1+a 0-E/2)^2+(1+a 1-E/2)^2+(1+a 2-E/2)^2) +
      2*(t 0^2+t 1^2+t 2^2)
  ring

theorem shape_det_upper_from_witness (p : Fin 4 → Space) (d u F0 : ℝ) (hd : 0<d)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hE : deficitSum p d≤1)
    (hu : u≤normSq3 (offShape p d)) (hF0 : 0≤F0)
    (hF : F0≤max 0 (6*u-(deficitSum p d)^2/3)) :
    let m := 1-deficitSum p d/6
    (gramShape p d).det≤min (m^3) (detCapValue m F0) := by
  let E := deficitSum p d
  let a := pairDeficit p d
  let t := offShape p d
  let M := shapeModel E a t
  let m := 1-E/6
  have hm : 0≤m := by dsimp [m]; linarith only [hE]
  have ha i : 0≤a i := add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
  have ht : ∀ i, |t i|≤a i/2 := t_shape_abs p d hd hp
  have hS : (∑ i,a i)=E := deficit_sum_groups p d
  let hM : M.IsHermitian := shape_hermitian E a t
  let e := hM.eigenvalues
  have he (i : Fin 3) : 0≤e i := by
    have hs := spectral_form_bounds M hM (1-E) (1+E/2) (fun z => by
      change (1-E)*normSq3 z≤form3 (shapeModel E a t) z ∧ form3 (shapeModel E a t) z≤(1+E/2)*normSq3 z
      rw [form3_shape]
      exact quadratic_shape_bounds a t z E ha hS ht) i
    exact (sub_nonneg.mpr hE).trans hs.1
  have he_sum : (∑ i,e i)=3*m := by
    have hte : M.trace = ∑ i,e i := hM.trace_eq_sum_eigenvalues
    rw [←hte,Matrix.trace_fin_three]
    have h := hS
    simp only [Fin.sum_univ_three] at h
    simp [M,shapeModel,m]
    linarith only [h]
  have hs2 : (∑ i,(e i)^2)=(∑ i,(1+a i-E/2)^2)+2*normSq3 t :=
    (eig_square_trace M hM).trans (shape_trace_sq_formula E a t)
  let x := e 0-m
  let y := e 1-m
  let z := e 2-m
  have hXYZ : x+y+z=0 := by
    simp only [Fin.sum_univ_three] at he_sum
    dsimp [x,y,z]
    linarith only [he_sum]
  have hvar : x^2+y^2+z^2 = (∑ i,(a i-E/3)^2)+2*normSq3 t := by
    simp only [Fin.sum_univ_three] at hS he_sum hs2 ⊢
    dsimp [x,y,z,m] at *
    linear_combination hs2 - (2-E/3)*he_sum + (2-E/3)*hS
  have hh0 : 0≤x^2+y^2+z^2 := by positivity
  have hFraw : 6*u-E^2/3≤x^2+y^2+z^2 := by
    have h := shape_F_of_entries E a t ha ht hS
    rw [hvar]
    linarith only [h,hu]
  have hFbig : x^2+y^2+z^2≤6*m^2 := by
    simp only [Fin.sum_univ_three] at he_sum
    have sqe : (e 0+e 1+e 2)^2=(3*m)^2 := by rw [he_sum]
    dsimp [x,y,z]
    nlinarith only [sqe, mul_nonneg (he 0) (he 1), mul_nonneg (he 0) (he 2), mul_nonneg (he 1) (he 2),
      show (e 0+e 1+e 2-3*m)*m=0 by rw [he_sum,sub_self,zero_mul]]
  have h := determinant_upper3 m x y z F0 hm hXYZ hF0 (hF.trans (max_le hh0 hFraw)) hFbig
    (by dsimp [x]; linarith only [he 0]) (by dsimp [y]; linarith only [he 1])
    (by dsimp [z]; linarith only [he 2])
  rw [gram_eq_shapeModel p d hd]
  change M.det ≤ _
  have hdet : M.det=∏ i,e i := hM.det_eq_prod_eigenvalues
  rw [hdet,Fin.prod_univ_three]
  have h0 : m+x=e 0 := by dsimp [x]; ring
  have h1 : m+y=e 1 := by dsimp [y]; ring
  have h2 : m+z=e 2 := by dsimp [z]; ring
  rwa [h0,h1,h2] at h

#print axioms witness_edge_deficit
#print axioms shape_T_bound_of_gate
#print axioms shape_det_upper_from_witness
end
end OSP.PalCircumcontact
