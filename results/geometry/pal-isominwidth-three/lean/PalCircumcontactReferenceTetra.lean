import PalCircumcontactShape

namespace OSP.PalCircumcontact
open Set Finset
open scoped BigOperators

noncomputable def chartWeight (y : Fin 3→ℝ) (i : Fin 4) : ℝ :=
    (1+inner3 (refSign i) y)/4

theorem chart_weights_sum (y : Fin 3→ℝ) : ∑ i,chartWeight y i=1 := by
  simp [chartWeight,inner3,refSign,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem chart_weight_vertex (i j : Fin 4) : chartWeight (refSign j) i=if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [chartWeight,inner3,refSign,Fin.sum_univ_three,Matrix.cons_val_two]

theorem chart_weight_inverse (y : Fin 3→ℝ) (j : Fin 3) :
    (∑ i,chartWeight y i*refSign i j)=y j := by
  fin_cases j <;> simp [chartWeight,inner3,refSign,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

theorem chart_weights_affine (x y : Fin 3→ℝ) (a b : ℝ) (h : a+b=1) (i : Fin 4) :
    chartWeight (a • x+b • y) i=a*chartWeight x i+b*chartWeight y i := by
  simp only [chartWeight,inner3,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  linear_combination -(1/4:ℝ)*h

theorem chart_tetra (y : Fin 3→ℝ) :
    y∈convexHull ℝ (range refSign) ↔ ∀ i,0≤chartWeight y i := by
  constructor
  · intro hy
    apply convexHull_min _ _ hy
    · rintro _ ⟨j,rfl⟩ i
      rw [chart_weight_vertex]
      split <;> norm_num
    · intro x hx z hz a b ha hb hab
      change ∀ i,0≤chartWeight (a • x+b • z) i
      intro i
      rw [chart_weights_affine x z a b hab i]
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hz i))
  · intro hy
    have he : ∑ i,chartWeight y i • refSign i = y := by
      ext j
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using chart_weight_inverse y j
    rw [←he]
    exact (convex_convexHull ℝ _).sum_mem (fun i _=>hy i) (by simpa using chart_weights_sum y)
      (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)

theorem chart_edge_in_strip (y : Fin 3→ℝ) (i j : Fin 4) (hij : i≠j)
    (hi : chartWeight y i=0) (hj : chartWeight y j=0) :
    ∃ k : Fin 3, |y k|=1 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [chartWeight,inner3,refSign,Fin.sum_univ_three] at hi hj
  all_goals first
    | exact ⟨0,by rw [show y 0=1 by linarith only [hi,hj]]; norm_num⟩
    | exact ⟨0,by rw [show y 0= -1 by linarith only [hi,hj]]; norm_num⟩
    | exact ⟨1,by rw [show y 1=1 by linarith only [hi,hj]]; norm_num⟩
    | exact ⟨1,by rw [show y 1= -1 by linarith only [hi,hj]]; norm_num⟩
    | exact ⟨2,by rw [show y 2=1 by linarith only [hi,hj]]; norm_num⟩
    | exact ⟨2,by rw [show y 2= -1 by linarith only [hi,hj]]; norm_num⟩

#print axioms chart_tetra
#print axioms chart_edge_in_strip
end OSP.PalCircumcontact
