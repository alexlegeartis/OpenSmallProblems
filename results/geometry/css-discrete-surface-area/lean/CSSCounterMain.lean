import CSSCounterTranslation
namespace OSP.CSS
open scoped BigOperators
open Finset Set

theorem ecs_affineIndependent : AffineIndependent ℝ ecsP := by
  apply (affineIndependent_iff_of_fintype ℝ ecsP).mpr
  intro w s h
  rw [Finset.weightedVSub_eq_linear_combination _ s] at h
  have E : w=(fun _=>0) := ecs_coeffs_unique w _ (by simpa using s) (by simpa using h)
  exact fun i=>congrFun E i

theorem ecs_lattice_vertices (i : Fin 13) : ecsP i∈ecsLattice := by
  refine Fin.cases ?_ (fun j=>?_) i
  · refine ⟨fun j=>-(ecsA j.succ:ℤ),?_⟩
    ext j
    simp [ecsZCast,ecsP]
  · refine ⟨fun k=>if j=k then 1 else 0,?_⟩
    ext k
    by_cases h:j=k <;> simp [ecsZCast,ecsP,h]

theorem ecs_open_box_in_hull (x : E12) (hx : ∀ j,|x j|<(1:ℝ)/100) : x∈ecsSimplex := by
  let s := ∑ j,x j
  let a := (1-s)/30
  let w : Fin 13→ℝ := Fin.cons a (fun j=>x j+a*(ecsA j.succ:ℝ))
  have sp : s≤(12:ℝ)/100 := by
    calc
      s ≤ ∑ _ : Fin 12,(1:ℝ)/100 := Finset.sum_le_sum (fun j _=>(abs_lt.mp (hx j)).2.le)
      _ = _ := by norm_num
  have ha : (1:ℝ)/100≤a := by unfold a; linarith
  have hp (j:Fin 12) : (1:ℝ)≤ecsA j.succ := by exact_mod_cast ecsA_pos j.succ
  have ws : ∀ i,0≤w i := by
    intro i
    refine Fin.cases (by exact le_trans (by norm_num : (0:ℝ)≤1/100) ha) (fun j=>?_) i
    change 0≤x j+a*(ecsA j.succ:ℝ)
    have H : a≤a*(ecsA j.succ:ℝ) := by nlinarith [mul_nonneg (show 0≤a by linarith) (sub_nonneg.mpr (hp j))]
    linarith [(abs_lt.mp (hx j)).1]
  have C : (∑ j : Fin 12,ecsA j.succ)=29 := by decide +kernel
  have Cr : (∑ j : Fin 12,(ecsA j.succ:ℝ))=29 := by exact_mod_cast C
  have ws' : (∑ i,w i)=1 := by
    rw [Fin.sum_univ_succ]
    change a+∑ j,(x j+a*(ecsA j.succ:ℝ))=1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Cr]
    unfold a s
    ring
  refine mem_convexHull_of_exists_fintype w ecsP ws ws' Set.mem_range_self ?_
  ext j
  rw [ecs_combination_apply]
  change x j+a*(ecsA j.succ:ℝ)-a*(ecsA j.succ:ℝ)=x j
  ring

theorem ecs_zero_in_interior : (0:E12)∈interior ecsSimplex := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ (show (0:ℝ)<1/100 by norm_num)) ?_
  intro x h
  apply ecs_open_box_in_hull
  rw [Metric.mem_ball,dist_zero_right] at h
  intro j
  have H : ‖x j‖≤‖x‖ := norm_le_pi_norm x j
  rw [Real.norm_eq_abs] at H
  exact H.trans_lt h

theorem css_A_equality_counterexample :
    AffineIndependent ℝ ecsP ∧ (∀ i,ecsP i∈ecsLattice) ∧
    (0:E12)∈interior ecsSimplex ∧ (0:E12)∈ecsLattice ∧
    radius ecsSimplex ecsLattice=6 ∧ ¬StdAffineBuilt ecsSimplex :=
  ⟨ecs_affineIndependent,ecs_lattice_vertices,ecs_zero_in_interior,ecsLattice.zero_mem,
    ecs_radius_eq_six,ecs_not_stdAffineBuilt⟩

#print axioms css_A_equality_counterexample
end OSP.CSS
