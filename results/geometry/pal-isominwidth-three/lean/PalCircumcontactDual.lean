import PalCircumcontactAxis

namespace OSP.PalCircumcontact
open Finset Matrix
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

def gramAct (M : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3→ℝ) →ₗ[ℝ] (Fin 3→ℝ) where
  toFun := act3 M
  map_add' x y := by
    ext i
    simp only [act3,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    ext i
    simp only [act3,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl; intro j hj; ring

theorem gramAct_bijective (M : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (hk : 0<k)
    (hM : ∀ y, k*normSq3 y≤form3 M y) :
    Function.Bijective (gramAct M) := by
  have h : Function.Injective (gramAct M) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hf
    have h1 := (mul_pos hk (normSq3_pos hf)).trans_le (hM x)
    rw [form_action_eq] at h1
    change act3 M x=0 at hx
    rw [hx] at h1
    simp [inner3] at h1
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩

def gramSolid (p : Fin 4→Space) (d : ℝ) :=
  ∃ k : ℝ, 0<k ∧ ∀ y,k * normSq3 y≤form3 (gramShape p d) y

theorem actual_gramSolid (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (hE : deficitSum p d<1) : gramSolid p d := by
  refine ⟨1-deficitSum p d,sub_pos.mpr hE,?_⟩
  intro y
  rw [gram_eq_shapeModel p d hd,form3_shape]
  exact (quadratic_shape_bounds _ _ _ _
    (fun i => add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _))
    (deficit_sum_groups p d) (t_shape_abs p d hd hp)).1

def dualCoord (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k : Fin 3→ℝ) : Fin 3→ℝ :=
  Classical.choose ((gramAct_bijective _ _ (Classical.choose_spec hM).1 (Classical.choose_spec hM).2).2 k)

theorem dualCoord_eq (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k : Fin 3→ℝ) :
    act3 (gramShape p d) (dualCoord p d hM k)=k :=
  Classical.choose_spec ((gramAct_bijective _ _ (Classical.choose_spec hM).1 (Classical.choose_spec hM).2).2 k)

theorem axes_bilinear (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (x y : Fin 3→ℝ) :
    ⟪axesLinear p x,axesLinear p y⟫_ℝ=gScale d*inner3 x (act3 (gramShape p d) y) := by
  change ⟪(∑ i,x i • affineAxis p i),(∑ i,y i • affineAxis p i)⟫_ℝ=_
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,inner3,act3,gramShape,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  have hg : gScale d ≠ 0 := by unfold gScale; positivity
  field_simp

def dualVector (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k : Fin 3→ℝ) : Space :=
  axesLinear p (dualCoord p d hM k)

theorem axes_inner_dual (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d)
    (x k : Fin 3→ℝ) :
    ⟪axesLinear p x,dualVector p d hM k⟫_ℝ=gScale d*inner3 x k := by
  rw [dualVector,axes_bilinear p d hd,dualCoord_eq]

theorem point_inner_dual (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d)
    (w : Fin 4→ℝ) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) (x k : Fin 3→ℝ) :
    ⟪dualVector p d hM k,axisPoint p x⟫_ℝ = gScale d*inner3 (x-equilibriumCoord w) k := by
  rw [real_inner_comm (axisPoint p x) (dualVector p d hM k)]
  have he : axisPoint p x = axesLinear p (x-equilibriumCoord w) := by
    rw [map_sub,axisPoint,balance_axis_coords p w hw hbal,sub_eq_add_neg,add_comm]
    rfl
  rw [he,axes_inner_dual p d hd]

#print axioms point_inner_dual
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Finset Matrix
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem dualCoord_add (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k l : Fin 3→ℝ) :
    dualCoord p d hM (k+l)=dualCoord p d hM k+dualCoord p d hM l := by
  apply (gramAct_bijective _ _ (Classical.choose_spec hM).1 (Classical.choose_spec hM).2).1
  rw [map_add]
  change act3 (gramShape p d) (dualCoord p d hM (k+l)) =
    act3 (gramShape p d) (dualCoord p d hM k)+act3 (gramShape p d) (dualCoord p d hM l)
  simp only [dualCoord_eq]

theorem dualCoord_sub (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k l : Fin 3→ℝ) :
    dualCoord p d hM (k-l)=dualCoord p d hM k-dualCoord p d hM l := by
  apply (gramAct_bijective _ _ (Classical.choose_spec hM).1 (Classical.choose_spec hM).2).1
  rw [map_sub]
  change act3 (gramShape p d) (dualCoord p d hM (k-l)) =
    act3 (gramShape p d) (dualCoord p d hM k)-act3 (gramShape p d) (dualCoord p d hM l)
  simp only [dualCoord_eq]

theorem dualVector_add (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k l : Fin 3→ℝ) :
    dualVector p d hM (k+l)=dualVector p d hM k+dualVector p d hM l := by
  simp [dualVector,dualCoord_add]

theorem dualVector_sub (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (k l : Fin 3→ℝ) :
    dualVector p d hM (k-l)=dualVector p d hM k-dualVector p d hM l := by
  simp [dualVector,dualCoord_sub]

theorem form_dual_norm (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (k : Fin 3→ℝ) :
    ‖dualVector p d hM k‖^2 = gScale d*inner3 (dualCoord p d hM k) k := by
  rw [←real_inner_self_eq_norm_sq]
  exact axes_inner_dual p d hd hM _ _

theorem inner3_smul_left (a : ℝ) (x y : Fin 3→ℝ) : inner3 (a • x) y=a*inner3 x y := by
  simp [inner3,Finset.mul_sum,mul_assoc]

theorem nSq3_scale (a : ℝ) (x : Fin 3→ℝ) : normSq3 (a • x)=a^2*normSq3 x := by
  simp [normSq3,Finset.mul_sum,mul_pow]

theorem inner3_self (x : Fin 3→ℝ) : inner3 x x=normSq3 x := by simp [inner3,normSq3,pow_two]

theorem normSq3_sub (x y : Fin 3→ℝ) : normSq3 (x-y)=normSq3 x+normSq3 y-2*inner3 x y := by
  simp [normSq3,inner3,Fin.sum_univ_three]
  ring

theorem gram_inverse_form_bounds (M : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hS : ∀ i j,M i j=M j i)
    (hM : ∀ x, a*normSq3 x≤form3 M x ∧ form3 M x≤b*normSq3 x)
    (y k : Fin 3→ℝ) (hy : act3 M y=k) :
    normSq3 k/b ≤ inner3 y k ∧ inner3 y k≤normSq3 k/a := by
  have he : form3 M y=inner3 y k := by rw [form_action_eq,hy]
  have hN : ∀ z, 0≤form3 M z := by
    intro z
    have H : 0≤normSq3 z := Finset.sum_nonneg fun _ _=>sq_nonneg _
    exact (mul_nonneg ha.le H).trans (hM z).1
  refine ⟨?_,?_⟩
  · let z := b⁻¹ • k
    have hg := hN (y-z)
    rw [form3_sub M y z hS,he,hy,inner3_smul_left,inner3_self] at hg
    have hq := (hM z).2
    change form3 M z ≤ b*normSq3 (b⁻¹ • k) at hq
    rw [nSq3_scale] at hq
    have he2 : b*(b⁻¹^2*normSq3 k)=normSq3 k/b := by field_simp
    have he3 : b⁻¹*normSq3 k=normSq3 k/b := by ring
    rw [he2] at hq
    change 0 ≤ inner3 y k+form3 M z-2*(b⁻¹*normSq3 k) at hg
    rw [he3] at hg
    linarith only [hg,hq]
  · have hz := (hM y).1
    rw [he] at hz
    have h2 : 0≤normSq3 (a • y-k) := Finset.sum_nonneg fun _ _=>sq_nonneg _
    rw [normSq3_sub,nSq3_scale,inner3_smul_left] at h2
    apply (le_div_iff₀ ha).2
    have H := mul_le_mul_of_nonneg_left hz ha.le
    nlinarith only [H,h2]

#print axioms gram_inverse_form_bounds
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Finset Matrix
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem actual_shape_form (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (y : Fin 3→ℝ) :
    let E := deficitSum p d
    (1-E)*normSq3 y≤form3 (gramShape p d) y ∧ form3 (gramShape p d) y≤(1+E/2)*normSq3 y := by
  dsimp
  rw [gram_eq_shapeModel p d hd,form3_shape]
  exact (quadratic_shape_bounds _ _ _ _
    (fun i => add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _))
    (deficit_sum_groups p d) (t_shape_abs p d hd hp))

theorem actual_dual_norm_bounds (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (y : Fin 3→ℝ) :
    let E := deficitSum p d
    gScale d*(normSq3 y/(1+E/2))≤‖dualVector p d hM y‖^2 ∧
      ‖dualVector p d hM y‖^2≤gScale d*(normSq3 y/(1-E)) := by
  dsimp
  rw [form_dual_norm p d hd hM]
  have hL : 0<1-deficitSum p d := by have := hE.2; linarith
  have hU : 0<1+deficitSum p d/2 := by have := hE.1; linarith
  have H := gram_inverse_form_bounds (gramShape p d) _ _ hL hU (gramShape_symm p d)
    (actual_shape_form p d hd hp) _ y (dualCoord_eq p d hM y)
  have hs : 0≤gScale d := by unfold gScale; positivity
  exact ⟨mul_le_mul_of_nonneg_left H.1 hs,mul_le_mul_of_nonneg_left H.2 hs⟩

theorem shape_face_normals_negative (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i j : Fin 4) (hij : i≠j) :
    ⟪dualVector p d hM (refSign i),dualVector p d hM (refSign j)⟫_ℝ<0 := by
  let E := deficitSum p d
  have h4 : normSq3 (refSign i+refSign j)=4 := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [normSq3,refSign,Fin.sum_univ_three,Matrix.cons_val_two]
  have h8 : normSq3 (refSign i-refSign j)=8 := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [normSq3,refSign,Fin.sum_univ_three,Matrix.cons_val_two]
  have hL : 0<1-E := by change 0<1-deficitSum p d; have := hE.2; linarith
  have hU : 0<1+E/2 := by change 0<1+deficitSum p d/2; have := hE.1; linarith
  have h := (actual_dual_norm_bounds p d hd hp hM hE (refSign i+refSign j)).2
  have h' := (actual_dual_norm_bounds p d hd hp hM hE (refSign i-refSign j)).1
  rw [h4,dualVector_add] at h
  rw [h8,dualVector_sub] at h'
  have hs : 0<gScale d := by unfold gScale; positivity
  have hn : 4/(1-E)<8/(1+E/2) := by
    apply (div_lt_div_iff₀ hL hU).2
    change (4:ℝ)*(1+deficitSum p d/2)<8*(1-deficitSum p d)
    linarith only [hE.2]
  have HQ := h.trans_lt ((mul_lt_mul_of_pos_left hn hs).trans_le h')
  rw [norm_add_sq_real,norm_sub_sq_real] at HQ
  linarith only [HQ]

#print axioms shape_face_normals_negative
end
end OSP.PalCircumcontact
