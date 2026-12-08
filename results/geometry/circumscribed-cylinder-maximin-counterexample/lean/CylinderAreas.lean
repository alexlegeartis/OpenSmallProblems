import CylinderFacetData
namespace OSP.Cylinder
noncomputable section

theorem cross_exact (l : Label) :
    cross3 (tv₁ l-tv₀ l) (tv₂ l-tv₀ l) = (2*t^2) • normal l ∨
    cross3 (tv₁ l-tv₀ l) (tv₂ l-tv₀ l) = (-(2*t^2)) • normal l := by
  rcases l with ⟨⟨⟨i,j⟩,hij⟩,a,b⟩
  fin_cases i <;> fin_cases j <;> (try exact False.elim (hij rfl)) <;>
    fin_cases a <;> fin_cases b
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · right; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · left; funext z; fin_cases z <;>
      norm_num [cross3,tv₀,tv₁,tv₂,baseI,baseJ,e,normal,sig,corner,s,t,Pi.smul_apply,Pi.sub_apply,
        show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide,
        show (⟨2, by decide⟩ : Fin 3) = 2 by decide, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]

theorem coordinate_bounded {x : V} (hx : x∈body) (i : Fin 3) : |x i| ≤ 1 := by
  have hs : 0≤s := by norm_num [s]
  have j : i+1 ≠ i := by fin_cases i <;> decide
  have H := body_subset_halfspaces hx i (i+1) j.symm
  exact (le_add_of_nonneg_right (mul_nonneg hs (abs_nonneg _))).trans H

theorem body_compact : IsCompact body := by
  have hC : IsCompact (Set.Icc (fun _ : Fin 3 => (-1:ℝ)) (fun _ => 1)) := isCompact_Icc
  apply hC.of_isClosed_subset
  · rw [actual_body]
    rw [show halfspaces = (⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i≠j, {x : V | |x i|+s*|x j|≤1}) by ext x; simp [halfspaces]]
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro h
    have hi : Continuous (fun x : V => |x i|) := (continuous_apply i).abs
    have hj : Continuous (fun x : V => |x j|) := (continuous_apply j).abs
    exact isClosed_le (hi.add (continuous_const.mul hj)) continuous_const
  · intro x hx
    exact ⟨fun i => (abs_le.mp (coordinate_bounded hx i)).1,fun i => (abs_le.mp (coordinate_bounded hx i)).2⟩

theorem zero_interior : (0 : V) ∈ interior body := by
  have ht : 0<t := by norm_num [t]
  have hs : Metric.ball (0:V) t ⊆ body := by
    intro x hx
    apply cube_mem_body
    have H : ‖x‖<t := by simpa [Metric.mem_ball,dist_eq_norm] using hx
    intro i
    have h : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i)
    exact h.trans H.le
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds _ ht) hs)

theorem body_symmetric (x : V) : x∈body ↔ -x∈body := by
  rw [actual_body]
  constructor <;> intro h i j hj <;> simpa using h i j hj

#print axioms cross_exact
#print axioms body_compact
#print axioms zero_interior
end
end OSP.Cylinder
