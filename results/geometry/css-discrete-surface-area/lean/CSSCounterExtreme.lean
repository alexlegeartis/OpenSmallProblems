import CSSCounterTerminal
import Mathlib.Analysis.Convex.Extreme

namespace OSP.CSS
open scoped BigOperators
open Finset

theorem ecs_relation_coeffs (w : Fin 13→ℝ) (h : ∑ i,w i • ecsP i=0) (j : Fin 12) :
    w j.succ=w 0*(ecsA j.succ:ℝ) := by
  have E := congrFun h j
  rw [ecs_combination_apply] at E
  change w j.succ-w 0*(ecsA j.succ:ℝ)=0 at E
  linarith

theorem ecs_coeffs_unique (a b : Fin 13→ℝ) (hs : (∑ i,a i)=(∑ i,b i))
    (h : (∑ i,a i • ecsP i)=(∑ i,b i • ecsP i)) : a=b := by
  let v (i : Fin 13) := a i-b i
  have hv : (∑ i,v i • ecsP i)=0 := by
    simp only [v,sub_smul,Finset.sum_sub_distrib,h,sub_self]
  have hz : (∑ i,v i)=0 := by simp only [v,Finset.sum_sub_distrib,hs,sub_self]
  have C : (∑ j : Fin 12,ecsA j.succ)=29 := by decide +kernel
  have Cr : (∑ j : Fin 12,(ecsA j.succ:ℝ))=29 := by exact_mod_cast C
  rw [Fin.sum_univ_succ] at hz
  simp_rw [ecs_relation_coeffs v hv,←Finset.mul_sum,Cr] at hz
  have hz0 : v 0=0 := by linarith
  have H (i : Fin 13) : v i=0 := Fin.cases hz0 (fun j=>by
    rw [ecs_relation_coeffs v hv,hz0,zero_mul]) i
  funext i
  exact sub_eq_zero.mp (H i)

theorem ecs_vertices_extreme (i : Fin 13) : ecsP i∈ecsSimplex.extremePoints ℝ := by
  classical
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ (Set.mem_range_self i),?_⟩
  intro x hx y hy h
  obtain ⟨a,b,ha,hb,hab,hv⟩ := h
  obtain ⟨u,hu,us,uv⟩ := convexHull_range_coeffs ecsP x hx
  obtain ⟨w,hw,ws,wv⟩ := convexHull_range_coeffs ecsP y hy
  let s (j : Fin 13) := a*u j+b*w j
  let e (j : Fin 13) : ℝ := if j=i then 1 else 0
  have es : (∑ j,e j)=1 := by simp [e]
  have ev : (∑ j,e j • ecsP j)=ecsP i := by simp [e,ite_smul]
  have S : (∑ j,s j)=1 := by
    simp only [s,Finset.sum_add_distrib,←Finset.mul_sum,us,ws,mul_one,hab]
  have E : (∑ j,s j • ecsP j)=ecsP i := by
    simp only [s,add_smul,←smul_smul,Finset.sum_add_distrib,←Finset.smul_sum,uv,wv,hv]
  have eq : s=e := ecs_coeffs_unique s e (S.trans es.symm) (E.trans ev.symm)
  have hu0 (j : Fin 13) (hj : j≠i) : u j=0 := by
    have H := congrFun eq j
    simp only [s,e,if_neg hj] at H
    have T : 0≤b*w j := mul_nonneg hb.le (hw j)
    have U : 0≤a*u j := mul_nonneg ha.le (hu j)
    have Z : a*u j=0 := by linarith
    exact (mul_eq_zero.mp Z).resolve_left ha.ne'
  have hi : u i=1 := by
    have U : (∑ j,u j)=u i := sum_eq_single i (fun j _ h=>hu0 j h) (by simp)
    linarith
  have ue : u=e := by
    funext j
    by_cases h:j=i
    · subst j; simp [e,hi]
    · simp [e,h,hu0 j h]
  rw [ue,ev] at uv
  exact uv.symm

theorem ecs_zero_in_simplex : (0 : Fin 12→ℝ)∈ecsSimplex := by
  have C : (∑ i,ecsA i)=30 := by decide +kernel
  have Cr : (∑ i,(ecsA i:ℝ))=30 := by exact_mod_cast C
  refine mem_convexHull_of_exists_fintype (fun i=>(ecsA i:ℝ)/30) ecsP
    (fun i=>div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_ Set.mem_range_self ?_
  · rw [←Finset.sum_div,Cr]
    norm_num
  · ext j
    rw [ecs_combination_apply]
    have e0 : ecsA 0=1 := by decide
    simp [e0]
    ring

theorem ecs_zero_not_vertex : (0 : Fin 12→ℝ)∉Set.range ecsP := by
  rintro ⟨i,hi⟩
  revert hi
  refine Fin.cases ?_ (fun j=>?_) i
  · intro h
    have H := congrFun h (0:Fin 12)
    change -(ecsA (Fin.succ (0:Fin 12)):ℝ)=0 at H
    have hp : (0:ℝ)<ecsA (Fin.succ (0:Fin 12)) := by exact_mod_cast ecsA_pos _
    linarith
  · intro h
    have H := congrFun h j
    simp [ecsP] at H

#print axioms ecs_vertices_extreme
#print axioms ecs_zero_in_simplex
end OSP.CSS
