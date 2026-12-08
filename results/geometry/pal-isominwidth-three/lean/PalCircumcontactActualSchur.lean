import PalCircumcontactDual
import PalCircumcontactSchurColumns

namespace OSP.PalCircumcontact
open Finset Matrix
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

def axisUnit (i : Fin 3) : Fin 3→ℝ := fun j => if i=j then 1 else 0
def axisTail (i : Fin 3) (x y : ℝ) : Fin 3→ℝ := fun j =>
    if i=j then 0 else if i+1=j then x else y

@[simp] theorem inner_axisUnit (y : Fin 3→ℝ) (i : Fin 3) : inner3 y (axisUnit i) = y i := by
  fin_cases i <;> simp [inner3,axisUnit,Fin.sum_univ_three]

theorem inner_gramAct_comm (M : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i j,M i j=M j i)
    (x y : Fin 3→ℝ) : inner3 x (act3 M y)=inner3 y (act3 M x) := by
  simp only [inner3,act3,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  rw [h j i]
  ring

theorem cyc_shapeAction (E : ℝ) (a t y : Fin 3→ℝ) (i : Fin 3) :
    act3 (shapeModel E a t) y i =
      (1+a i-E/2)*y i+t (i+2)*y (i+1)+t (i+1)*y (i+2) := by
  fin_cases i <;> simp [act3,shapeModel,Fin.sum_univ_three,show (-1:Fin 3)=2 by decide,show (-2:Fin 3)=1 by decide,
    show (-1-2:Fin 3)=0 by decide,show (-2-1:Fin 3)=0 by decide] <;> ring

theorem cyc_tailShape (E : ℝ) (a t : Fin 3→ℝ) (i : Fin 3) (x y : ℝ) :
    form3 (shapeModel E a t) (axisTail i x y) =
      twoQuad (1+a (i+1)-E/2) (t i) (1+a (i+2)-E/2) x y := by
  fin_cases i <;> simp [form3_shape,axisTail,Fin.sum_univ_three,twoQuad] <;> ring

theorem cyc_tail_norm (i : Fin 3) (x y : ℝ) :
    normSq3 (axisTail i x y)=x^2+y^2 := by
  fin_cases i <;> simp [normSq3,axisTail,Fin.sum_univ_three] <;> ring

def reciprocalDual (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (i : Fin 3) : ℝ :=
  1/(dualCoord p d hM (axisUnit i) i)

theorem reciprocalDual_pos (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (i : Fin 3) :
    0<dualCoord p d hM (axisUnit i) i := by
  let y := dualCoord p d hM (axisUnit i)
  have hmy := dualCoord_eq p d hM (axisUnit i)
  have hy : y≠0 := by
    intro h
    rw [show dualCoord p d hM (axisUnit i)=y from rfl,h] at hmy
    have hh := congrFun hmy i
    simp [act3,axisUnit] at hh
  have h := (mul_pos (Classical.choose_spec hM).1 (normSq3_pos hy)).trans_le ((Classical.choose_spec hM).2 y)
  rw [form_action_eq,show act3 (gramShape p d) y=axisUnit i from hmy,inner_axisUnit] at h
  exact h

theorem actual_schur_columns (p : Fin 4→Space) (d R : ℝ) (hd : 0<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1)
    (hR : ∀ i,‖p i‖=R) (hbal : (∑ i,w i • p i)=0)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i : Fin 3) :
    let E := deficitSum p d
    let a := pairDeficit p d i
    let v := equilibriumCoord w i
    let t := offShape p d
    let G := (t (i+1))^2+(t (i+2))^2
    let h := reciprocalDual p d hM i
    (1+a-E/2)-G/(1-E)≤h ∧ h≤(1+a-E/2)-G/(1+E/2) ∧ h*|v|≤|t i|+G/(1-E) := by
  dsimp
  let E := deficitSum p d
  let A := pairDeficit p d
  let t := offShape p d
  let y := dualCoord p d hM (axisUnit i)
  let z := equilibriumCoord w
  have hm : gramShape p d=shapeModel E A t := gram_eq_shapeModel p d hd
  have hL : 0<1-E := by dsimp [E]; have := hE.2; linarith
  have hU : 0<1+E/2 := by dsimp [E]; have := hE.1; linarith
  have hY : act3 (shapeModel E A t) y=axisUnit i := hm ▸ dualCoord_eq p d hM (axisUnit i)
  have hZ : act3 (gramShape p d) z=t := contact_action p d R hd w hR hw hbal
  have hz : z i=y i*t i+y (i+1)*t (i+1)+y (i+2)*t (i+2) := by
    have hh := inner_gramAct_comm (gramShape p d) (gramShape_symm p d) y z
    rw [hZ,show act3 (gramShape p d) y=axisUnit i from dualCoord_eq p d hM (axisUnit i),inner_axisUnit] at hh
    rw [←hh]
    fin_cases i <;> simp [inner3,Fin.sum_univ_three] <;> ring
  have hy0 := reciprocalDual_pos p d hM i
  change 0<y i at hy0
  have hN x q := actual_shape_form p d hd hp (axisTail i x q)
  simp only [hm,cyc_tailShape,cyc_tail_norm] at hN
  have h1 := congrFun hY i
  have h2 := congrFun hY (i+1)
  have h3 := congrFun hY (i+2)
  rw [cyc_shapeAction] at h1 h2 h3
  have hy1 : (1+A i-E/2)*y i+t (i+2)*y (i+1)+t (i+1)*y (i+2)=1 := by simpa [axisUnit] using h1
  have hy2 : t (i+2)*y i+(1+A (i+1)-E/2)*y (i+1)+t i*y (i+2)=0 := by
    have H : i+(1:Fin 3)≠i := by fin_cases i <;> decide
    have h10 : i+1+2=i := by fin_cases i <;> decide
    have h11 : i+1+1=i+2 := by fin_cases i <;> decide
    simp [axisUnit,Ne.symm H,h10,h11] at h2
    linear_combination h2
  have hy3 : t (i+1)*y i+t i*y (i+1)+(1+A (i+2)-E/2)*y (i+2)=0 := by
    have H : i+(2:Fin 3)≠i := by fin_cases i <;> decide
    have h10 : i+2+1=i := by fin_cases i <;> decide
    have h11 : i+2+2=i+1 := by fin_cases i <;> decide
    simp [axisUnit,Ne.symm H,h10,h11] at h3
    linear_combination h3
  obtain ⟨h1',h2',h3'⟩ := schur_column_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hy0 hL hU hN hy1 hy2 hy3 hz (by ring)
  refine ⟨?_,?_,?_⟩
  · change (1+A i-E/2)-((t (i+1))^2+(t (i+2))^2)/(1-E)≤1/y i
    simpa only [add_comm ((t (i+1))^2)] using h1'
  · change 1/y i≤(1+A i-E/2)-((t (i+1))^2+(t (i+2))^2)/(1+E/2)
    simpa only [add_comm ((t (i+1))^2)] using h2'
  · change (1/y i)*|z i|≤|t i|+((t (i+1))^2+(t (i+2))^2)/(1-E)
    rw [one_div,inv_mul_eq_div]
    simpa only [add_comm ((t (i+1))^2)] using h3'

#print axioms actual_schur_columns
end
end OSP.PalCircumcontact
