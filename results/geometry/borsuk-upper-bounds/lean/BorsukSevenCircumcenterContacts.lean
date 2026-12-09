import BorsukSevenCircumcenter
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

open Set Metric
open scoped RealInnerProductSpace

namespace OSP.Borsuk

theorem centered_enclosing_minimum_contact_hull {A : Set E7} {r : ℝ}
    (hA : IsCompact A) (hr : 0 < r) (hb : ∀ x∈A, ‖x‖ ≤ r)
    (hmin : ∀ d : E7, ∃ y∈A, r ≤ ‖y-d‖) :
    (0:E7) ∈ convexHull ℝ {x∈A | ‖x‖=r} := by
  classical
  by_contra! h0
  let K := {x∈A | ‖x‖=r}
  have hK : IsCompact K := hA.inter_right (isClosed_eq continuous_norm continuous_const)
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
    (isCompact_convexHull_seven hK).isClosed h0
  have hu' : 0 < u := by simpa using hu
  let v := (InnerProductSpace.toDual ℝ E7).symm f
  have hv (x : E7) : ⟪x,v⟫ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  let L := {x∈A | f x ≤ u/2}
  have hL : IsCompact L := hA.inter_right (isClosed_le f.continuous continuous_const)
  have gap : ∃ s : ℝ, s < r ∧ ∀ x∈L, ‖x‖ ≤ s := by
    by_cases h : L.Nonempty
    · obtain ⟨y,hy,hm⟩ := hL.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖y‖,lt_of_le_of_ne (hb y hy.1) ?_,fun x hx=>hm hx⟩
      intro heq
      have hh := hf y (subset_convexHull ℝ K ⟨hy.1,heq⟩)
      have hyy : f y ≤ u/2 := hy.2
      linarith
    · exact ⟨0,hr,fun x hx=>(h ⟨x,hx⟩).elim⟩
  obtain ⟨s,hs,hS⟩ := gap
  let t := min ((r-s)/(2*(‖v‖+1))) (u/(2*(‖v‖^2+1)))
  have ht : 0 < t := lt_min (div_pos (sub_pos.mpr hs) (by positivity))
    (div_pos hu' (by positivity))
  have hta : t * (2*(‖v‖+1)) ≤ r-s :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have htb : t * (2*(‖v‖^2+1)) ≤ u :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hta' : t * ‖v‖ < r-s := by nlinarith [mul_nonneg ht.le (norm_nonneg v)]
  have htb' : t * ‖v‖^2 < u := by nlinarith [mul_nonneg ht.le (sq_nonneg ‖v‖)]
  obtain ⟨x,hx,hxbig⟩ := hmin (t • v)
  have hnorm : ‖t • v‖=t*‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  by_cases hxl : f x ≤ u/2
  · have h1 := norm_sub_le x (t • v)
    have h2 := hS x ⟨hx,hxl⟩
    rw [hnorm] at h1
    linarith
  · have h1 := norm_sub_sq_real x (t • v)
    rw [real_inner_smul_right,hv,hnorm] at h1
    have h2 := (sq_le_sq₀ (norm_nonneg _) hr.le).2 (hb x hx)
    have h3 := (sq_le_sq₀ hr.le (norm_nonneg _)).2 hxbig
    have hx' : u/2 < f x := lt_of_not_ge hxl
    have hh := mul_pos ht (show 0 < 2*f x-t*‖v‖^2 by linarith)
    nlinarith only [h1,h2,h3,hh]

#print axioms centered_enclosing_minimum_contact_hull
end OSP.Borsuk
