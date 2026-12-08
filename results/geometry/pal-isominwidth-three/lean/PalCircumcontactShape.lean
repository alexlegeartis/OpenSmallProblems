import PalCircumcontactGeometry

namespace OSP.PalCircumcontact
open Set Matrix Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

def refSign (i : Fin 4) (j : Fin 3) : ℝ :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] i j
def affineCenter (p : Fin 4→Space) : Space := (1/4:ℝ) • (∑ i,p i)
def affineAxis (p : Fin 4→Space) (j : Fin 3) : Space := (1/4:ℝ) • (∑ i,refSign i j • p i)

theorem affineParity_repr (p : Fin 4→Space) (i : Fin 4) :
    p i = affineCenter p + ∑ j, refSign i j • affineAxis p j := by
  fin_cases i <;>
    simp [refSign,affineCenter,affineAxis,Fin.sum_univ_four,Fin.sum_univ_three] <;> module

def ePairPlus (j : Fin 3) : Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3)] j
def ePairMinus (j : Fin 3) : Fin 4 × Fin 4 := ![(2,3),(1,3),(1,2)] j
def rawError1 (p : Fin 4→Space) (d : ℝ) (j : Fin 3) : ℝ :=
  deficit p d (ePairPlus j).1 (ePairPlus j).2
def rawError2 (p : Fin 4→Space) (d : ℝ) (j : Fin 3) : ℝ :=
  deficit p d (ePairMinus j).1 (ePairMinus j).2
def gScale (d : ℝ) : ℝ := d^2/8
def gramShape (p : Fin 4→Space) (d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ⟪affineAxis p i,affineAxis p j⟫/gScale d
def pairDeficit (p : Fin 4→Space) (d : ℝ) (i : Fin 3) : ℝ := rawError1 p d i+rawError2 p d i
def offShape (p : Fin 4→Space) (d : ℝ) (i : Fin 3) : ℝ := (rawError2 p d i-rawError1 p d i)/2

theorem edgeNorm_eq (a b : Space) :
    ‖(2:ℝ) • a+(2:ℝ) • b‖^2 = 4*(‖a‖^2+‖b‖^2+2*⟪a,b⟫) ∧
    ‖(2:ℝ) • a-(2:ℝ) • b‖^2 = 4*(‖a‖^2+‖b‖^2-2*⟪a,b⟫) := by
  constructor
  · rw [← smul_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),mul_pow,norm_add_sq_real]
    ring
  · rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),mul_pow,norm_sub_sq_real]
    ring

theorem plus_edge_axis (p : Fin 4→Space) (j : Fin 3) :
    p (ePairPlus j).1-p (ePairPlus j).2 =
      (2:ℝ) • affineAxis p (j+1) + (2:ℝ) • affineAxis p (j+2) := by
  fin_cases j <;>
    simp [ePairPlus,affineAxis,refSign,Fin.sum_univ_four] <;> module

theorem minus_edge_axis (p : Fin 4→Space) (j : Fin 3) :
    p (ePairMinus j).1-p (ePairMinus j).2 =
      (2:ℝ) • affineAxis p (j+1) - (2:ℝ) • affineAxis p (j+2) ∨
    p (ePairMinus j).1-p (ePairMinus j).2 =
      (2:ℝ) • affineAxis p (j+2) - (2:ℝ) • affineAxis p (j+1) := by
  fin_cases j
  · left
    simp [ePairMinus,affineAxis,refSign,Fin.sum_univ_four] <;> module
  · right
    simp [ePairMinus,affineAxis,refSign,Fin.sum_univ_four] <;> module
  · left
    simp [ePairMinus,affineAxis,refSign,Fin.sum_univ_four] <;> module

theorem gramOff_eq (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (j : Fin 3) :
    gramShape p d (j+1) (j+2)=offShape p d j := by
  have hne₁ : (ePairPlus j).1 ≠ (ePairPlus j).2 := by fin_cases j <;> decide
  have hne₂ : (ePairMinus j).1 ≠ (ePairMinus j).2 := by fin_cases j <;> decide
  unfold gramShape gScale offShape rawError1 rawError2 deficit
  rw [if_neg hne₁,if_neg hne₂,plus_edge_axis]
  have hh := edgeNorm_eq (affineAxis p (j+1)) (affineAxis p (j+2))
  rw [hh.1]
  rcases minus_edge_axis p j with h|h
  · rw [h,hh.2]
    field_simp
    ring
  · rw [h,norm_sub_rev,hh.2]
    field_simp
    ring

#print axioms affineParity_repr
#print axioms gramOff_eq
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Matrix Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

theorem gramShape_symm (p : Fin 4→Space) (d : ℝ) (i j : Fin 3) :
    gramShape p d i j=gramShape p d j i := by
  unfold gramShape
  rw [real_inner_comm]

theorem deficit_sum_groups (p : Fin 4→Space) (d : ℝ) :
    (∑ i, pairDeficit p d i)=deficitSum p d := by
  simp only [Fin.sum_univ_three,Fin.sum_univ_four,pairDeficit,rawError1,rawError2,
    ePairPlus,ePairMinus,deficitSum,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  norm_num
  simp only [deficit_symm p d (1:Fin 4) 0,deficit_symm p d (2:Fin 4) 0,deficit_symm p d (3:Fin 4) 0,
    deficit_symm p d (2:Fin 4) 1,deficit_symm p d (3:Fin 4) 1,deficit_symm p d (3:Fin 4) 2,
    show ∀ i, deficit p d i i=0 from fun i => if_pos rfl]
  ring

theorem gram_diag_pair (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (j : Fin 3) :
    gramShape p d (j+1) (j+1)+gramShape p d (j+2) (j+2)=2-pairDeficit p d j := by
  have hne₁ : (ePairPlus j).1 ≠ (ePairPlus j).2 := by fin_cases j <;> decide
  have hne₂ : (ePairMinus j).1 ≠ (ePairMinus j).2 := by fin_cases j <;> decide
  unfold gramShape gScale pairDeficit rawError1 rawError2 deficit
  rw [if_neg hne₁,if_neg hne₂,plus_edge_axis]
  have hh := edgeNorm_eq (affineAxis p (j+1)) (affineAxis p (j+2))
  rw [hh.1,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rcases minus_edge_axis p j with h|h
  · rw [h,hh.2]
    field_simp
    ring
  · rw [h,norm_sub_rev,hh.2]
    field_simp
    ring

theorem gram_diag_eq (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (i : Fin 3) :
    gramShape p d i i=1+pairDeficit p d i-deficitSum p d/2 := by
  have h₀ := gram_diag_pair p d hd 0
  have h₁ := gram_diag_pair p d hd 1
  have h₂ := gram_diag_pair p d hd 2
  have he := deficit_sum_groups p d
  simp only [Fin.sum_univ_three] at he
  have h₀' : gramShape p d 1 1+gramShape p d 2 2=2-pairDeficit p d 0 := h₀
  have h₁' : gramShape p d 2 2+gramShape p d 0 0=2-pairDeficit p d 1 := h₁
  have h₂' : gramShape p d 0 0+gramShape p d 1 1=2-pairDeficit p d 2 := h₂
  fin_cases i
  · change gramShape p d 0 0=1+pairDeficit p d 0-deficitSum p d/2
    linarith only [h₀',h₁',h₂',he]
  · change gramShape p d 1 1=1+pairDeficit p d 1-deficitSum p d/2
    linarith only [h₀',h₁',h₂',he]
  · change gramShape p d 2 2=1+pairDeficit p d 2-deficitSum p d/2
    linarith only [h₀',h₁',h₂',he]

def equilibriumCoord (w : Fin 4 → ℝ) (j : Fin 3) : ℝ := ∑ i, w i*refSign i j

theorem balance_axis_coords (p : Fin 4→Space) (w : Fin 4→ℝ)
    (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) :
    affineCenter p = -∑ j, equilibriumCoord w j • affineAxis p j := by
  have h :=
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
      congrArg (w i • ·) (affineParity_repr p i))
  simp only [smul_add,Finset.smul_sum,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,hw,one_smul,hbal] at h
  rw [Finset.sum_comm] at h
  simpa only [← Finset.sum_smul,equilibriumCoord,eq_neg_iff_add_eq_zero,eq_comm] using h

theorem regular_equal_norm_cross (p : Fin 4→Space) (R : ℝ) (hR : ∀ i, ‖p i‖=R) (j : Fin 3) :
    ⟪affineCenter p,affineAxis p j⟫ = -⟪affineAxis p (j+1),affineAxis p (j+2)⟫ := by
  have HH (i : Fin 4) := congrArg (fun z : Space => ⟪z,z⟫) (affineParity_repr p i)
  have hi0 := HH 0
  have hi1 := HH 1
  have hi2 := HH 2
  have hi3 := HH 3
  simp only [real_inner_self_eq_norm_sq (p _),hR] at hi0 hi1 hi2 hi3
  simp [refSign,Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] at hi0 hi1 hi2 hi3
  simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right] at hi0 hi1 hi2 hi3
  have L (j : Fin 3) (h : j=0 ∨ j=1 ∨ j=2) :
      ⟪affineCenter p,affineAxis p j⟫ = -⟪affineAxis p (j+1),affineAxis p (j+2)⟫ := by
    rcases h with rfl|rfl|rfl
    all_goals
      first
      | change ⟪affineCenter p,affineAxis p 0⟫ = -⟪affineAxis p 1,affineAxis p 2⟫
      | change ⟪affineCenter p,affineAxis p 1⟫ = -⟪affineAxis p 2,affineAxis p 0⟫
      | change ⟪affineCenter p,affineAxis p 2⟫ = -⟪affineAxis p 0,affineAxis p 1⟫
    all_goals linarith only [hi0,hi1,hi2,hi3,real_inner_comm (affineAxis p 0) (affineAxis p 1),
      real_inner_comm (affineAxis p 0) (affineAxis p 2),
      real_inner_comm (affineAxis p 1) (affineAxis p 2),
      real_inner_comm (affineCenter p) (affineAxis p 0),
      real_inner_comm (affineCenter p) (affineAxis p 1),
      real_inner_comm (affineCenter p) (affineAxis p 2)]
  exact L j (by fin_cases j <;> decide)

#print axioms gram_diag_eq
#print axioms balance_axis_coords
#print axioms regular_equal_norm_cross
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators
noncomputable section

def form3 (M : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3→ℝ) :=
  ∑ i, ∑ j, y i*M i j*y j
def normSq3 (y : Fin 3→ℝ) : ℝ := ∑ i, (y i)^2

/-- Direct Gershgorin-form estimate, for any actual symmetric three-dimensional shape. -/
theorem quadratic_shape_bounds (a t y : Fin 3→ℝ) (E : ℝ)
    (hA : ∀ i, 0≤a i) (hS : (∑ i,a i)=E) (ht : ∀ i, |t i| ≤a i/2) :
    (1-E)*normSq3 y ≤ (∑ i, (1+a i-E/2)*(y i)^2)+
      (∑ i, 2*t i*y (i+1)*y (i+2)) ∧
    (∑ i, (1+a i-E/2)*(y i)^2)+(∑ i,2*t i*y (i+1)*y (i+2)) ≤ (1+E/2)*normSq3 y := by
  have hterm (i : Fin 3) :
    -(a i/2*((y (i+1))^2+(y (i+2))^2))≤2*t i*y (i+1)*y (i+2) ∧
    2*t i*y (i+1)*y (i+2)≤a i/2*((y (i+1))^2+(y (i+2))^2) := by
    have hh : 2 * |y (i+1)| * |y (i+2)| ≤(y (i+1))^2+(y (i+2))^2 := by
      nlinarith only [sq_nonneg (|y (i+1)|-|y (i+2)|),sq_abs (y (i+1)),sq_abs (y (i+2))]
    apply abs_le.mp
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ = |t i| * (2 * |y (i+1)| * |y (i+2)|) := by ring
      _ ≤ (a i/2)*((y (i+1))^2+(y (i+2))^2) :=
        mul_le_mul (ht i) hh (by positivity) (by linarith only [hA i])
  have hL := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => (hterm i).1)
  have hR := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => (hterm i).2)
  have he : E=a 0+a 1+a 2 := by simpa only [Fin.sum_univ_three] using hS.symm
  have hi (i : Fin 3) : a i≤E := by
    rw [←hS]
    exact Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
  unfold normSq3
  simp only [Fin.sum_univ_three] at hL hR ⊢
  change -(a 0/2*(y 1^2+y 2^2))+-(a 1/2*(y 2^2+y 0^2))+-(a 2/2*(y 0^2+y 1^2)) ≤
    2*t 0*y 1*y 2+2*t 1*y 2*y 0+2*t 2*y 0*y 1 at hL
  change 2*t 0*y 1*y 2+2*t 1*y 2*y 0+2*t 2*y 0*y 1 ≤
    a 0/2*(y 1^2+y 2^2)+a 1/2*(y 2^2+y 0^2)+a 2/2*(y 0^2+y 1^2) at hR
  change _ ≤ _ + (2*t 0*y 1*y 2+2*t 1*y 2*y 0+2*t 2*y 0*y 1) ∧
    _ + (2*t 0*y 1*y 2+2*t 1*y 2*y 0+2*t 2*y 0*y 1) ≤ _
  constructor
  · nlinarith only [hL,he,mul_nonneg (hA 0) (sq_nonneg (y 0)),
      mul_nonneg (hA 1) (sq_nonneg (y 1)),mul_nonneg (hA 2) (sq_nonneg (y 2)),
      congrArg (fun x => x*y 0^2) he,congrArg (fun x => x*y 1^2) he,congrArg (fun x => x*y 2^2) he]
  · nlinarith only [hR,he,mul_nonneg (sub_nonneg.mpr (hi 0)) (sq_nonneg (y 0)),
      mul_nonneg (sub_nonneg.mpr (hi 1)) (sq_nonneg (y 1)),mul_nonneg (sub_nonneg.mpr (hi 2)) (sq_nonneg (y 2)),
      congrArg (fun x => x*y 0^2) he,congrArg (fun x => x*y 1^2) he,congrArg (fun x => x*y 2^2) he]

#print axioms quadratic_shape_bounds
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators
noncomputable section

def inner3 (x y : Fin 3 → ℝ) := ∑ i,x i*y i
def act3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => ∑ j,M i j*x j
def meanMatrix (w : Fin 6 → ℝ) (M : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∑ k,w k*M k i j
def meanVec (w : Fin 6 → ℝ) (v : Fin 6 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ k,w k*v k i

theorem variance6 (w : Fin 6 → ℝ) (x : Fin 3 → ℝ) (y : Fin 6 → Fin 3 → ℝ) (hw : (∑ k,w k)=1) :
    (∑ k,w k*normSq3 (y k-x)) =
      (∑ k,w k*normSq3 (y k))-normSq3 (meanVec w y)+normSq3 (x-meanVec w y) := by
  let G := fun k : Fin 6 => ∑ i : Fin 3, (y k i)^2
  let H := fun k : Fin 6 => ∑ i : Fin 3, 2*y k i*x i
  let R := ∑ i : Fin 3, (x i)^2
  let L := ∑ i : Fin 3, (meanVec w y i)^2
  let C := ∑ i : Fin 3, 2*x i*meanVec w y i
  have hf (k : Fin 6) : normSq3 (y k-x)=G k-H k+R := by simp [normSq3,G,H,R,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hh : (∑ k,w k*H k)=C := by
    dsimp [H,C,meanVec]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hr : normSq3 (x-meanVec w y)=R-C+L := by
    simp [normSq3,R,C,L,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  change (∑ k,w k*normSq3 (y k-x))=(∑ k,w k*G k)-L+normSq3 (x-meanVec w y)
  simp only [hf,hr,mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,hh,← Finset.sum_mul,hw,one_mul]
  ring

theorem form_action_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3→ℝ) :
    form3 M x=inner3 x (act3 M x) := by
  unfold form3 inner3 act3
  simp only [Finset.mul_sum,mul_assoc]

theorem form3_sub (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3→ℝ)
    (hM : ∀ i j, M i j=M j i) :
    form3 M (x-y)=form3 M x+form3 M y-2*inner3 y (act3 M x) := by
  have hs : (∑ i, ∑ j, (x i*M i j)*y j) = ∑ i,∑ j,(y i*M i j)*x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hM j i]
    ring
  unfold form3 inner3 act3
  simp only [Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,← mul_assoc,hs]
  ring_nf
  simp_rw [← Finset.sum_mul]
  ring

theorem mean_form3 (w : Fin 6→ℝ) (M : Fin 6→Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3→ℝ) :
    (∑ k,w k*form3 (M k) x)= form3 (meanMatrix w M) x := by
  unfold form3 meanMatrix
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem mean_inner3 (w : Fin 6→ℝ) (T : Fin 6→Fin 3→ℝ) (x : Fin 3→ℝ) :
    (∑ k,w k*inner3 x (T k))=inner3 x (meanVec w T) := by
  unfold inner3 meanVec
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem fractional_identity (w : Fin 6→ℝ) (M : Fin 6→Matrix (Fin 3) (Fin 3) ℝ)
    (t y : Fin 6→Fin 3→ℝ) (x : Fin 3→ℝ)
    (hM : ∀ k i j,(M k) i j=(M k) j i) (hT : ∀ k, act3 (M k) (y k)=t k)
    (hX : act3 (meanMatrix w M) x=meanVec w t) :
    (∑ k,w k*inner3 (y k) (t k))-inner3 x (meanVec w t)=
      ∑ k,w k*form3 (M k) (y k-x) := by
  simp_rw [form3_sub _ _ _ (hM _),form_action_eq _ (y _),hT]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [show (∑ x_1, w x_1 * (2 * inner3 x (t x_1))) = 2*(∑ x_1, w x_1 * inner3 x (t x_1)) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring),
    mean_inner3,mean_form3,form_action_eq,hX]
  ring

#print axioms variance6
#print axioms fractional_identity
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

theorem center_norm_eq (p : Fin 4→Space) (R : ℝ) (hR : ∀ i, ‖p i‖=R) :
    R^2=‖affineCenter p‖^2+∑ i,‖affineAxis p i‖^2 := by
  have HH (i : Fin 4) := congrArg (fun z : Space => ⟪z,z⟫) (affineParity_repr p i)
  have hi0 := HH 0
  have hi1 := HH 1
  have hi2 := HH 2
  have hi3 := HH 3
  simp only [real_inner_self_eq_norm_sq (p _),hR] at hi0 hi1 hi2 hi3
  simp [refSign,Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] at hi0 hi1 hi2 hi3
  simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right] at hi0 hi1 hi2 hi3
  simp only [Fin.sum_univ_three,← real_inner_self_eq_norm_sq]
  linarith only [hi0,hi1,hi2,hi3]

theorem gram_energy (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (x : Fin 3→ℝ) :
    form3 (gramShape p d) x = ‖∑ i,x i • affineAxis p i‖^2/gScale d := by
  simp only [form3,gramShape,← real_inner_self_eq_norm_sq,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_comm (affineAxis p i) (affineAxis p j)]
  ring

theorem contact_action (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (w : Fin 4→ℝ) (hR : ∀ i, ‖p i‖=R)
    (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) :
    act3 (gramShape p d) (equilibriumCoord w) = offShape p d := by
  funext j
  have h := regular_equal_norm_cross p R hR j
  rw [balance_axis_coords p w hw hbal,inner_neg_left,sum_inner] at h
  have hh : (∑ i, ⟪equilibriumCoord w i • affineAxis p i, affineAxis p j⟫) =
      ⟪affineAxis p (j+1), affineAxis p (j+2)⟫ := by linarith only [h]
  rw [← gramOff_eq p d hd j]
  change (∑ i,gramShape p d j i * equilibriumCoord w i)=_
  rw [gramShape]
  change (∑ i,gramShape p d j i * equilibriumCoord w i)=
    ⟪affineAxis p (j+1),affineAxis p (j+2)⟫/gScale d
  rw [← hh,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [gramShape,real_inner_smul_left,real_inner_comm (affineAxis p j) (affineAxis p i)]
  ring

theorem xi_form_identity (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (w : Fin 4→ℝ) (hR : ∀ i, ‖p i‖=R)
    (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) :
    xi R d = deficitSum p d/2-form3 (gramShape p d) (equilibriumCoord w) := by
  have hg (i : Fin 3) : gramShape p d i i=‖affineAxis p i‖^2/gScale d := by
    rw [gramShape,real_inner_self_eq_norm_sq]
  have hh (i : Fin 3) : ‖affineAxis p i‖^2 =
      (1+pairDeficit p d i-deficitSum p d/2)*gScale d := by
    rw [← gram_diag_eq p d hd i,hg]
    exact (div_mul_cancel₀ _ (show gScale d ≠ 0 from by unfold gScale; positivity)).symm
  have hS : (∑ i,‖affineAxis p i‖^2)=(3-deficitSum p d/2)*gScale d := by
    simp only [hh,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,deficit_sum_groups,Nat.cast_ofNat]
    ring
  have hg := center_norm_eq p R hR
  rw [hS,balance_axis_coords p w hw hbal,norm_neg] at hg
  rw [gram_energy p d hd,xi]
  unfold gScale at hg ⊢
  rw [hg]
  field_simp
  ring

#print axioms contact_action
#print axioms xi_form_identity
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators
noncomputable section

def cornerIndex (k : Fin 6) : Fin 3 := ![0,0,1,1,2,2] k
def cornerSign (k : Fin 6) : ℝ := ![1,-1,1,-1,1,-1] k
def cornerA (E : ℝ) (k : Fin 6) (i : Fin 3) : ℝ :=
  if i=cornerIndex k then E else 0
def cornerT (E : ℝ) (k : Fin 6) (i : Fin 3) : ℝ :=
  if i=cornerIndex k then cornerSign k*E/2 else 0
def cornerY (E : ℝ) (k : Fin 6) (i : Fin 3) : ℝ :=
  if i=cornerIndex k then cornerSign k*E/(2+E) else 0
def shapeModel (E : ℝ) (a t : Fin 3→ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i=j then 1+a i-E/2 else t (-i-j)
def cornerMatrix (E : ℝ) (k : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  shapeModel E (cornerA E k) (cornerT E k)

theorem shapeModel_symm (E : ℝ) (a t : Fin 3→ℝ) (i j : Fin 3) :
    shapeModel E a t i j=shapeModel E a t j i := by
  by_cases h : i=j
  · subst j; rfl
  · unfold shapeModel
    rw [if_neg h,if_neg (Ne.symm h)]
    congr 1
    abel

theorem form3_shape (E : ℝ) (a t y : Fin 3→ℝ) :
    form3 (shapeModel E a t) y =
      (∑ i,(1+a i-E/2)*(y i)^2)+(∑ i,2*t i*y (i+1)*y (i+2)) := by
  simp [form3,shapeModel,Fin.sum_univ_three,show (-1:Fin 3)=2 by decide,show (-2:Fin 3)=1 by decide,
    show (-1-2:Fin 3)=0 by decide,show (-2-1:Fin 3)=0 by decide]
  ring

theorem caseSign (k : Fin 6) : cornerSign k=1 ∨ cornerSign k= -1 := by
  fin_cases k <;> norm_num [cornerSign]

theorem signSq (k : Fin 6) : (cornerSign k)^2=1 := by
  rcases caseSign k with h|h <;> norm_num [h]

theorem cornerAction (E : ℝ) (hE : 0<E) (k : Fin 6) :
    act3 (cornerMatrix E k) (cornerY E k) = cornerT E k := by
  funext i
  have hsum : (∑ j, cornerMatrix E k i j*cornerY E k j) =
      cornerMatrix E k i (cornerIndex k) * (cornerSign k*E/(2+E)) := by
    unfold cornerY
    simp_rw [mul_ite,mul_zero]
    simp [Finset.sum_ite_eq']
  change (∑ j, cornerMatrix E k i j*cornerY E k j)=_
  rw [hsum]
  unfold cornerT cornerMatrix shapeModel cornerA
  by_cases hi : i=cornerIndex k
  · simp [hi]
    have hp : 0<2+E := by positivity
    field_simp
    ring
  · rw [if_neg hi,if_neg hi]
    have hi' : -i-cornerIndex k ≠ cornerIndex k := by
      rcases (show i=0 ∨ i=1 ∨ i=2 from by fin_cases i <;> decide) with rfl|rfl|rfl <;>
      rcases (show cornerIndex k=0 ∨ cornerIndex k=1 ∨ cornerIndex k=2 from by fin_cases k <;> decide) with h|h|h <;>
      simp_all <;> decide
    simp [cornerT,hi']

theorem cornerPSD (E : ℝ) (hE : 0≤E) (k : Fin 6) (y : Fin 3→ℝ) :
    (1-E)*normSq3 y ≤ form3 (cornerMatrix E k) y := by
  rw [cornerMatrix,form3_shape]
  apply (quadratic_shape_bounds _ _ _ _ ?_ ?_ ?_).1
  · intro i; unfold cornerA; split <;> linarith
  · simp [cornerA,Finset.sum_ite_eq']
  · intro i
    unfold cornerA cornerT
    by_cases h : i=cornerIndex k
    · rcases caseSign k with hs|hs <;> simp [h,hs,neg_div,abs_neg,abs_of_nonneg hE,show |E/2|=E/2 from abs_of_nonneg (by positivity)]
    · simp [h]

theorem cornerEnergies (E : ℝ) (hE : 0<E) (k : Fin 6) :
    inner3 (cornerY E k) (cornerT E k)=E^2/(2*(2+E)) ∧
    normSq3 (cornerY E k)=E^2/(2+E)^2 := by
  unfold inner3 normSq3 cornerY cornerT
  simp_rw [ite_mul,zero_mul,ite_pow,zero_pow (by decide : 2≠0)]
  simp only [mul_ite,mul_zero,ite_self]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hp : 0<2+E := by positivity
  constructor
  · rcases caseSign k with h|h <;> rw [h] <;> field_simp <;> ring
  · rw [div_pow,mul_pow,signSq,one_mul]

#print axioms cornerAction
#print axioms cornerPSD
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators
noncomputable section

def mixWeight (p : Fin 4→Space) (d : ℝ) (k : Fin 6) : ℝ :=
  ![rawError2 p d 0,rawError1 p d 0,rawError2 p d 1,rawError1 p d 1,
    rawError2 p d 2,rawError1 p d 2] k/deficitSum p d

theorem gram_eq_shapeModel (p : Fin 4→Space) (d : ℝ) (hd : 0<d) :
    gramShape p d = shapeModel (deficitSum p d) (pairDeficit p d) (offShape p d) := by
  ext i j
  have hD := gram_diag_eq p d hd
  have hO := gramOff_eq p d hd
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact hD 0
    | exact hD 1
    | exact hD 2
    | exact hO 0
    | exact hO 1
    | exact hO 2
    | exact (gramShape_symm p d _ _).trans (hO 0)
    | exact (gramShape_symm p d _ _).trans (hO 1)
    | exact (gramShape_symm p d _ _).trans (hO 2)

theorem mix_sum (p : Fin 4→Space) (d : ℝ) (hE : 0<deficitSum p d) :
    (∑ k,mixWeight p d k)=1 := by
  have h := deficit_sum_groups p d
  simp only [Fin.sum_univ_three,pairDeficit] at h
  simp [mixWeight,Fin.sum_univ_succ]
  field_simp
  linarith only [h]

theorem mix_nonneg (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hE : 0<deficitSum p d) (k : Fin 6) : 0≤mixWeight p d k := by
  have h (i : Fin 3) : 0 ≤ rawError1 p d i ∧ 0 ≤ rawError2 p d i :=
    ⟨deficit_nonneg p d hd hp _ _,deficit_nonneg p d hd hp _ _⟩
  apply div_nonneg _ hE.le
  fin_cases k
  all_goals
    first
    | exact (h 0).1
    | exact (h 0).2
    | exact (h 1).1
    | exact (h 1).2
    | exact (h 2).1
    | exact (h 2).2

theorem mean_corner (p : Fin 4→Space) (d : ℝ) (hE : 0<deficitSum p d) :
    meanVec (mixWeight p d) (cornerA (deficitSum p d))=pairDeficit p d ∧
    meanVec (mixWeight p d) (cornerT (deficitSum p d))=offShape p d ∧
    meanVec (mixWeight p d) (cornerY (deficitSum p d))=
      (fun i => 2*offShape p d i/(2+deficitSum p d)) := by
  have hp : 0<2+deficitSum p d := by positivity
  constructor
  · funext i
    fin_cases i <;> simp [meanVec,mixWeight,cornerA,cornerIndex,pairDeficit,Fin.sum_univ_succ] <;>
      field_simp <;> ring
  constructor
  · funext i
    fin_cases i <;> simp [meanVec,mixWeight,cornerT,cornerIndex,cornerSign,offShape,Fin.sum_univ_succ] <;>
      field_simp <;> ring
  · funext i
    fin_cases i <;> simp [meanVec,mixWeight,cornerY,cornerIndex,cornerSign,offShape,Fin.sum_univ_succ] <;>
      field_simp <;> ring

theorem mean_corner_matrix (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hE : 0<deficitSum p d) :
    meanMatrix (mixWeight p d) (cornerMatrix (deficitSum p d))=gramShape p d := by
  let E := deficitSum p d
  let w := mixWeight p d
  have hS : (∑ k,w k)=1 := mix_sum p d hE
  have hA := congrFun (mean_corner p d hE).1
  have hT := congrFun (mean_corner p d hE).2.1
  change ∀ i, (∑ k,w k*cornerA E k i)=pairDeficit p d i at hA
  change ∀ i, (∑ k,w k*cornerT E k i)=offShape p d i at hT
  rw [gram_eq_shapeModel p d hd]
  ext i j
  change (∑ k,w k*cornerMatrix E k i j)=shapeModel E (pairDeficit p d) (offShape p d) i j
  simp only [cornerMatrix,shapeModel,mul_ite]
  by_cases hij : i=j
  · simp only [hij,if_true,mul_add,mul_sub,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hS,hA,one_mul]
  · simp [hij,hT]

#print axioms mean_corner_matrix
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Matrix Finset
open scoped BigOperators
noncomputable section

theorem cauchy3 (x y : Fin 3→ℝ) : (inner3 x y)^2 ≤ normSq3 x*normSq3 y := by
  simp only [inner3,normSq3,Fin.sum_univ_three]
  nlinarith only [sq_nonneg (x 0*y 1-x 1*y 0),sq_nonneg (x 0*y 2-x 2*y 0),sq_nonneg (x 1*y 2-x 2*y 1)]

theorem form3_nonneg (y : Fin 3→ℝ) : 0≤normSq3 y := Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem normSq3_smul (a : ℝ) (y : Fin 3→ℝ) :
    normSq3 (fun i => a*y i)=a^2*normSq3 y := by
  simp only [normSq3,mul_pow,Finset.mul_sum]

theorem t_shape_abs (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d) (i : Fin 3) :
    |offShape p d i|≤pairDeficit p d i/2 := by
  have h₁ : 0≤rawError1 p d i := deficit_nonneg p d hd hp _ _
  have h₂ : 0≤rawError2 p d i := deficit_nonneg p d hd hp _ _
  apply abs_le.mpr
  unfold offShape pairDeficit
  constructor <;> linarith only [h₁,h₂]

theorem normSq3_off_bound (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d) :
    4*normSq3 (offShape p d) ≤ (deficitSum p d)^2 := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => t_shape_abs p d hd hp i)
  rw [← Finset.sum_div,deficit_sum_groups] at hh
  have hs : (∑ i,|offShape p d i|)^2 ≤ (deficitSum p d/2)^2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hh _
  have ht : normSq3 (offShape p d)≤(∑ i, |offShape p d i|)^2 := by
    simp only [normSq3,Fin.sum_univ_three]
    nlinarith only [sq_abs (offShape p d 0),sq_abs (offShape p d 1),sq_abs (offShape p d 2),
      mul_nonneg (abs_nonneg (offShape p d 0)) (abs_nonneg (offShape p d 1)),
      mul_nonneg (abs_nonneg (offShape p d 0)) (abs_nonneg (offShape p d 2)),
      mul_nonneg (abs_nonneg (offShape p d 1)) (abs_nonneg (offShape p d 2))]
  nlinarith only [ht.trans hs]

theorem shape_fractional_gate (p : Fin 4→Space) (w : Fin 4→ℝ) (R d : ℝ) (hd : 0<d)
    (hR : ∀ i, ‖p i‖=R) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hEmax : deficitSum p d<1) :
    let E := deficitSum p d
    let ξ := xi R d
    let T := normSq3 (offShape p d)
    E/(2+E)≤ξ ∧ ξ≤E/2 ∧ (1-E)*(E/2-ξ)≤T ∧
      (1-E)*(E^2-4*T)/(2+E)^2 ≤ ξ-E/(2+E) := by
  let E := deficitSum p d
  let ξ := xi R d
  let t := offShape p d
  let Y := equilibriumCoord w
  let Q := gramShape p d
  let a := pairDeficit p d
  let T := normSq3 t
  have hA (i : Fin 3) : 0≤a i := add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
  have hE : 0≤E := by change 0≤deficitSum p d; rw [← deficit_sum_groups p d]; exact Finset.sum_nonneg (fun i _ => hA i)
  have hpE : 0<1-E := sub_pos.mpr hEmax
  have h2E : 0<2+E := by positivity
  have hQlb : (1-E)*normSq3 Y≤form3 Q Y := by
    change _ ≤ form3 (gramShape p d) Y
    rw [gram_eq_shapeModel p d hd,form3_shape]
    exact (quadratic_shape_bounds a t Y E hA (deficit_sum_groups _ _) (t_shape_abs _ _ hd hp)).1
  have hQ0 : 0≤form3 Q Y := (mul_nonneg hpE.le (form3_nonneg Y)).trans hQlb
  have hxi : ξ=E/2-form3 Q Y := xi_form_identity p d R hd w hR hw hbal
  have hact : act3 Q Y=t := contact_action p d R hd w hR hw hbal
  have hdot : form3 Q Y=inner3 Y t := (form_action_eq _ _).trans (congrArg (inner3 Y) hact)
  have hT0 : 0≤T := form3_nonneg _
  have hTE : 4*T≤E^2 := normSq3_off_bound p d hd hp
  have h1 : (1-E)*(E/2-ξ)≤T := by
    rw [hxi,show E/2-(E/2-form3 Q Y)=form3 Q Y by ring]
    rcases hQ0.eq_or_lt with h0|hP
    · rw [← h0,mul_zero]; exact hT0
    have hC : (form3 Q Y)^2≤normSq3 Y*T := by rw [hdot]; exact cauchy3 Y t
    have hh : (1-E)*(form3 Q Y)^2 ≤ form3 Q Y*T := by
      have h₁ := mul_le_mul_of_nonneg_left hC hpE.le
      have h₂ := mul_le_mul_of_nonneg_right hQlb hT0
      nlinarith only [h₁,h₂]
    exact le_of_mul_le_mul_right (by simpa only [pow_two,← mul_assoc,mul_comm T (form3 Q Y)] using hh) hP
  have h2 : (1-E)*(E^2-4*T)/(2+E)^2≤ξ-E/(2+E) := by
    rcases hE.eq_or_lt with h0|hP
    · have hTZ : T=0 := by rw [←h0] at hTE; nlinarith only [hTE,hT0]
      have hQZ : form3 Q Y=0 := by rw [←h0,hTZ] at h1; simp only [sub_zero,one_mul] at h1; nlinarith only [h1,hxi,hQ0,h0]
      have hxiZ : ξ=0 := by rw [←h0,hQZ] at hxi; simpa using hxi
      simp [←h0,hTZ,hxiZ]
    let q := mixWeight p d
    have hq := mix_nonneg p d hd hp hP
    have hsum : (∑ k,q k)=1 := mix_sum p d hP
    have hm := mean_corner_matrix p d hd hP
    have hmt := (mean_corner p d hP).2.1
    have hmy : meanVec q (cornerY E) = (fun i => 2*offShape p d i/(2+E)) := (mean_corner p d hP).2.2
    have hAct : act3 (meanMatrix q (cornerMatrix E)) Y=meanVec q (cornerT E) := by rw [hm,hmt]; exact hact
    have hI := fractional_identity q (cornerMatrix E) (cornerT E) (cornerY E) Y
      (fun k => shapeModel_symm E (cornerA E k) (cornerT E k)) (cornerAction E hP) hAct
    have hlb : (1-E)*(∑ k,q k*normSq3 (cornerY E k-Y)) ≤
        ∑ k,q k*form3 (cornerMatrix E k) (cornerY E k-Y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hh := mul_le_mul_of_nonneg_left (cornerPSD E hE k (cornerY E k-Y)) (hq k)
      exact hh.trans' (by rw [← mul_assoc,mul_comm (1-E) (q k),mul_assoc])
    rw [← hI,hmt,← hdot,variance6 q Y (cornerY E) hsum,hmy] at hlb
    have he : (∑ k,q k*inner3 (cornerY E k) (cornerT E k))=E^2/(2*(2+E)) := by
      simp_rw [show ∀ k, inner3 (cornerY E k) (cornerT E k)=E^2/(2*(2+E)) from fun k => (cornerEnergies E hP k).1]
      rw [← Finset.sum_mul,hsum,one_mul]
    have hn : (∑ k,q k*normSq3 (cornerY E k))=E^2/(2+E)^2 := by
      simp_rw [show ∀ k, normSq3 (cornerY E k)=E^2/(2+E)^2 from fun k => (cornerEnergies E hP k).2]
      rw [← Finset.sum_mul,hsum,one_mul]
    rw [he,hn] at hlb
    have heq : normSq3 (fun i => 2*offShape p d i/(2+E))=4*T/(2+E)^2 := by
      have hh := normSq3_smul (2/(2+E)) t
      rw [show (fun i => 2*offShape p d i/(2+E))=(fun i => (2/(2+E))*t i) by funext i; dsimp [t]; ring]
      rw [hh,div_pow]
      dsimp only [T]
      ring
    rw [heq] at hlb
    have hnon' := mul_nonneg hpE.le (form3_nonneg (Y-fun i => 2*offShape p d i/(2+E)))
    have hr : E^2/(2*(2+E))-form3 Q Y=ξ-E/(2+E) := by rw [hxi]; field_simp; ring
    rw [hr] at hlb
    rw [show (1-E)*(E^2-4*T)/(2+E)^2=(1-E)*(E^2/(2+E)^2-4*T/(2+E)^2) by ring]
    rw [mul_add] at hlb
    linarith only [hlb,hnon']
  exact ⟨by have h := div_nonneg (mul_nonneg hpE.le (sub_nonneg.mpr hTE)) (sq_nonneg (2+E)); linarith only [h.trans h2],
    by linarith only [hxi,hQ0],h1,h2⟩

#print axioms shape_fractional_gate
end
end OSP.PalCircumcontact
