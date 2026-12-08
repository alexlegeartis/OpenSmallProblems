import CylinderMeasure
import CylinderDirection
import CylinderFrame
namespace OSP.Cylinder
noncomputable section

theorem sign_group (x : V) (p : IJ) :
    (∑ a : Fin 2, ∑ b : Fin 2, |dot (normal (p,a,b)) x|) =
      4 * pairTerm x p.val.1 p.val.2 := by
  have h := sign_sum (x p.val.1) (s*x p.val.2)
  rw [abs_mul,abs_of_pos (show 0<s by norm_num [s])] at h
  simpa [dot_normal,baseI,baseJ,Fin.sum_univ_two,lin,sig,pairTerm,sub_eq_add_neg,
    add_assoc] using h

theorem actual_sum (x : V) : (∑ l : Label, |dot (normal l) x|) = 4*ordSum x := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,sign_group]
  rw [← Finset.mul_sum]
  congr 1
  have hP : (Finset.univ : Finset IJ) =
      {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,0),by decide⟩,
       ⟨(1,2),by decide⟩,⟨(2,0),by decide⟩,⟨(2,1),by decide⟩} := by decide
  rw [hP]
  simp [ordSum]
  ring

def radius (u : V) : ℝ := sSup {r : ℝ | 0≤r ∧ r • u ∈ body}
def normalized (u a b : V) : ℝ :=
  2 * projectionArea body a b * radius u / vol3 body

theorem radius_exact {u : V} {i j k : Fin 3} (hij : i≠j) (hik : i≠k)
    (hjk : j≠k) (hkj : |u k|≤|u j|) (hji : |u j|≤|u i|) (hpos : 0 < |u i|) :
    radius u = 1/(|u i|+s* |u j|) := by
  have hs : 0 < s := by norm_num [s]
  have hP : 0 ≤ 1/(|u i|+s* |u j|) := by positivity
  apply IsGreatest.csSup_eq
  exact ⟨⟨hP,(radial_closed hij hik hjk hkj hji hpos hP).mpr le_rfl⟩,
    fun r hr => (radial_closed hij hik hjk hkj hji hpos hr.1).mp hr.2⟩

theorem normalized_closed (h : ClassicalPolyhedralFormulas) (u a b : V) (hf : Frame u a b)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k)
    (hjk : j≠k) (hkj : |u k|≤|u j|) (hji : |u j|≤|u i|) (hpos : 0 < |u i|) :
    normalized u a b = ordSum u / (2*(|u i|+s* |u j|)) := by
  obtain ⟨hv,hp⟩ := body_actual_measures h
  rw [normalized, hv,hp u a b hf,radius_exact hij hik hjk hkj hji hpos,actual_sum]
  have hs : 0 < s := by norm_num [s]
  have hden : 0 < |u i|+s* |u j| := by positivity
  have ht : t≠0 := by norm_num [t]
  field_simp
  ring

theorem normalized_lower (h : ClassicalPolyhedralFormulas) (u a b : V) (hf : Frame u a b) :
    (77:ℝ)/50 ≤ normalized u a b := by
  obtain ⟨i,j,k,hij,hik,hjk,hkj,hji⟩ := sorting3 (fun i => |u i|)
  have hne : u≠0 := by intro hh; have H := hf.1; simp [hh,dot] at H
  have hp := abs_largest_pos hij hik hjk hkj hji hne
  rw [normalized_closed h u a b hf i j k hij hik hjk hkj hji hp]
  exact sorted_ratio hij hik hjk hkj hji hp

theorem minimum_exact (h : ClassicalPolyhedralFormulas) :
    IsLeast {r : ℝ | ∃ u a b : V, Frame u a b ∧ r = normalized u a b} ((77:ℝ)/50) := by
  refine ⟨?_,?_⟩
  · let u : V := fun i => if i=0 then (4:ℝ)/5 else if i=1 then (3:ℝ)/5 else 0
    have u0 : u 0 = (4:ℝ)/5 := by simp [u]
    have u1 : u 1 = (3:ℝ)/5 := by simp [u,show (1 : Fin 3)≠0 by decide]
    have u2 : u 2 = 0 := by simp [u,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide]
    have hu : frameDot u u=1 := by norm_num [frameDot,Fin.sum_univ_three,u0,u1,u2]
    obtain ⟨a,b,hF⟩ := exists_orthonormal_frame u hu
    have hf : Frame u a b := ⟨hu,hF⟩
    refine ⟨u,a,b,hf,?_⟩
    rw [normalized_closed h u a b hf 0 1 2 (by decide) (by decide) (by decide)
      (by norm_num [u0,u1,u2]) (by norm_num [u0,u1,u2]) (by norm_num [u0,u1,u2])]
    norm_num [ordSum,pairTerm,u0,u1,u2,s,max_def]
  · rintro r ⟨u,a,b,hf,rfl⟩
    exact normalized_lower h u a b hf

theorem cylinder_counterexample (h : ClassicalPolyhedralFormulas) :
    IsCompact body ∧ Convex ℝ body ∧ (0:V)∈interior body ∧
    (∀ x, x∈body ↔ -x∈body) ∧
    (∀ u : V, dot u u=1 → ∃ a b : V, Frame u a b) ∧
    IsLeast {r : ℝ | ∃ u a b : V, Frame u a b ∧ r = normalized u a b} ((77:ℝ)/50) ∧
    (3:ℝ)/2 < 77/50 := by
  refine ⟨body_compact,convex_convexHull _ _,zero_interior,body_symmetric,?_,minimum_exact h,by norm_num⟩
  intro u hu
  obtain ⟨a,b,hF⟩ := exists_orthonormal_frame u hu
  exact ⟨a,b,hu,hF⟩

#print axioms normalized_lower
#print axioms minimum_exact
#print axioms cylinder_counterexample
end
end OSP.Cylinder
