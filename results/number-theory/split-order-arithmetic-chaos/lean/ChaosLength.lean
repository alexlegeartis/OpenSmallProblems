import ChaosAxes
import ChaosRoot
import ChaosModular
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace OSP.Chaos
open Real
open scoped Matrix
noncomputable section

theorem timeDiag_add (t s : ℝ) : timeDiag (t+s) = timeDiag t * timeDiag s := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timeDiag,Matrix.mul_apply,Fin.sum_univ_two] <;>
    rw [← exp_add] <;> congr 1 <;> ring

theorem timeDiag_zero : timeDiag 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [timeDiag,Matrix.one_apply]

theorem axis_eq_of_eigen (T : SLZ) (x y t : ℝ) (h : y<x)
    (hx : eigenAt (castMat T.val) x (exp (t/2)))
    (hy : eigenAt (castMat T.val) y (exp (-t/2))) :
    castSL T * axisFrame x y h = axisFrame x y h * timeDiag t := by
  obtain ⟨h00,h10⟩ := (eigenAt_iff ..).mp hx
  obtain ⟨h01,h11⟩ := (eigenAt_iff ..).mp hy
  apply Subtype.ext
  ext i j
  have H (k l : Fin 2) :
      ((castSL T * axisFrame x y h).val) k l =
        (castMat T.val * ((axisFrame x y h).val)) k l := rfl
  rw [H]
  rw [Matrix.SpecialLinearGroup.coe_mul]
  unfold axisFrame timeDiag
  change (castMat T.val * ((√(x-y))⁻¹ • (!![x,y;1,1] : RM))) i j =
    (((√(x-y))⁻¹ • (!![x,y;1,1] : RM)) *
      (!![exp (t/2),0;0,exp (-t/2)] : RM)) i j
  rw [Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | assumption | simpa only [mul_comm] using h00 | simpa only [mul_comm] using h01

theorem eigen_of_axis_eq (T : SLZ) (x y t : ℝ) (h : y<x)
    (hEq : castSL T * axisFrame x y h = axisFrame x y h * timeDiag t) :
    eigenAt (castMat T.val) x (exp (t/2)) := by
  apply (eigenAt_iff ..).mpr
  have H (k : Fin 2) :
      (castMat T.val * ((axisFrame x y h).val)) k 0 =
        (((axisFrame x y h).val) * (timeDiag t).val) k 0 :=
    congrArg (fun B : SLR => B.val k 0) hEq
  have H' (k : Fin 2) :
      (castMat T.val * (!![x,y;1,1] : RM)) k 0 =
        ((!![x,y;1,1] : RM) * (!![exp (t/2),0;0,exp (-t/2)] : RM)) k 0 := by
    have hh := H k
    unfold axisFrame timeDiag at hh
    change (castMat T.val * ((√(x-y))⁻¹ • (!![x,y;1,1] : RM))) k 0 =
      (((√(x-y))⁻¹ • (!![x,y;1,1] : RM)) *
        (!![exp (t/2),0;0,exp (-t/2)] : RM)) k 0 at hh
    rw [Matrix.mul_smul,Matrix.smul_mul] at hh
    simp only [Matrix.smul_apply,smul_eq_mul] at hh
    exact mul_left_cancel₀ (inv_ne_zero (sqrt_ne_zero'.mpr (sub_pos.mpr h))) hh
  have ha := H' 0
  have hb := H' 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at ha hb
  exact ⟨by simpa [mul_comm] using ha,hb⟩

theorem return_sub (A : SLR) (t L : ℝ)
    (ht : modPoint (A*timeDiag t)=modPoint A)
    (hL : modPoint (A*timeDiag L)=modPoint A) :
    modPoint (A*timeDiag (L-t))=modPoint A := by
  have hp (v : ℝ) (hv : modPoint (A*timeDiag v)=modPoint A) :
      ∃ T : SLZ, castSL T * A = A*timeDiag v :=
    Quotient.exact hv.symm
  obtain ⟨T,hT⟩ := hp t ht
  obtain ⟨W,hW⟩ := hp L hL
  apply Eq.symm
  apply Quotient.sound
  refine ⟨W*T⁻¹,?_⟩
  rw [map_mul,map_inv,mul_assoc]
  have hInv : (castSL T)⁻¹*A = A*timeDiag (-t) := by
    have H := congrArg (fun z => (castSL T)⁻¹*z*timeDiag (-t)) hT
    simp only [inv_mul_cancel_left,mul_assoc,← timeDiag_add,add_neg_cancel,timeDiag_zero,mul_one] at H
    exact H.symm
  rw [hInv,← mul_assoc,hW,mul_assoc,← timeDiag_add,sub_eq_add_neg]

theorem pell_axis_least_period {D c b a : ℕ} (hD : 1<D) (hSf : Squarefree D)
    (hp : Pell D c b) (hc : 1<c) (hb : 0<b) (hg : content c a<c)
    (hxy : conjugateRoot D c b a < rootVal D c b a) :
    hasLeastPeriod (axisFrame (rootVal D c b a) (conjugateRoot D c b a) hxy)
      (4*log (unit D c b)) := by
  let x := rootVal D c b a
  let y := conjugateRoot D c b a
  let A := axisFrame x y hxy
  let u := unit D c b
  let L := 4*log u
  have hc₀ : 0<c := by omega
  have hu : 1<u := unit_gt_one (by omega) hc₀ hb
  have hupos : 0<u := by linarith
  have hLpos : 0<L := mul_pos (by norm_num) (log_pos hu)
  have he₁ : exp (L/2) = u^2 := by
    rw [show L/2 = log u + log u by dsimp [L]; ring,exp_add,exp_log hupos,sq]
  have he₂ : exp (-L/2) = (conjUnit D c b)^2 := by
    have hinv := eq_inv_of_mul_eq_one_right (pell_unit_inverse hp)
    rw [hinv, inv_pow]
    change exp (-L/2) = (u^2)⁻¹
    rw [← he₁,← exp_neg]
    congr 1
    ring
  have hL : modPoint (A*timeDiag L)=modPoint A := by
    apply Eq.symm
    apply Quotient.sound
    refine ⟨⟨tMat c a,tMat_det ..⟩,?_⟩
    exact axis_eq_of_eigen _ x y L hxy (he₁ ▸ tMat_eigen D c b a hp hc₀)
      (he₂ ▸ conjugate_eigen (a:=a) hp hc₀)
  refine ⟨hLpos,hL,fun t ht hreturn => ?_⟩
  by_contra! hlt
  let v := min t (L-t)
  have hv : 0<v := lt_min ht (sub_pos.mpr hlt)
  have hhalf : v≤L/2 := by
    change min t (L-t)≤_
    rcases le_total t (L-t) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hret : modPoint (A*timeDiag v)=modPoint A := by
    rcases le_total t (L-t) with h | h
    · simpa [v,min_eq_left h] using hreturn
    · simpa [v,min_eq_right h] using return_sub A t L hreturn hL
  obtain ⟨T,hT⟩ : ∃ G : SLZ, castSL G*A=A*timeDiag v := Quotient.exact hret.symm
  have he := eigen_of_axis_eq T x y v hxy hT
  have hbig : 1 < exp (v/2) := by exact one_lt_exp_iff.mpr (by linarith)
  have hsmall : exp (v/2) ≤ u := by
    rw [← exp_log hupos]
    apply exp_le_exp.mpr
    unfold L at hhalf
    linarith
  have hbig' : 1 < |exp (v/2)| := by rwa [abs_of_pos (exp_pos _)]
  have hsmall' : |exp (v/2)| ≤ u := by rwa [abs_of_pos (exp_pos _)]
  exact root_trace_exclusion hD hSf hp hc hb hg T.val T.property _ he hbig'
    (trace_abs_bound_from_eigen hp T.val T.property _ he hbig' hsmall')

#print axioms pell_axis_least_period
end
end OSP.Chaos
