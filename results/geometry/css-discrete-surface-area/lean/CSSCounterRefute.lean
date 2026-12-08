import CSSCounterBuilt
namespace OSP.CSS
open scoped BigOperators
open Finset

lemma ecsP_injective : Function.Injective ecsP := by
  classical
  intro i j h
  let u (k : Fin 13) : ℝ := if k=i then 1 else 0
  let v (k : Fin 13) : ℝ := if k=j then 1 else 0
  have H : u=v := ecs_coeffs_unique u v (by simp [u,v]) (by simpa [u,v,ite_smul] using h)
  by_contra hn
  have e := congrFun H i
  simp [u,v,hn] at e

lemma ecs_own_centroid_ne_zero : baryCenter ecsP≠0 := by
  intro h
  have H := congrFun h (0:Fin 12)
  unfold baryCenter at H
  rw [ecs_combination_apply] at H
  have e : ecsA 1=5 := by decide
  simp [e] at H
  norm_num at H

lemma no_affine_simplex_with_integral_centroid {ι : Type} [Fintype ι] [Nontrivial ι]
    (p : ι→E12) (hp : AffineIndependent ℝ p)
    (hl : baryCenter p∈ecsLattice) (he : convexHull ℝ (Set.range p)=ecsSimplex) : False := by
  classical
  have bc : baryCenter p=0 := by
    -- The witness in the preceding construction has this exact center.
    obtain ⟨x',hx',y',hy',hneq,hopen⟩ :
        ∃ x'∈convexHull ℝ (Set.range p), ∃ y'∈convexHull ℝ (Set.range p),
          x'≠baryCenter p ∧ baryCenter p∈openSegment ℝ x' y' := baryCenter_has_open_witness p hp
    rw [he] at hx' hy'
    have W' := (convex_convexHull _ _).openSegment_subset hx' hy' hopen
    exact (ecs_terminal_forward (baryCenter p) W' hl).resolve_right (by
      rintro ⟨i,R⟩
      rw [←R] at hopen hneq
      exact hneq ((mem_extremePoints_iff_left.mp (ecs_vertices_extreme i)).2 x' hx' y' hy' hopen))
  have eq : Set.range p=Set.range ecsP := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      have T := ai_vertices_extreme p hp i
      rw [he] at T
      exact extremePoints_convexHull_subset T
    · rintro _ ⟨i,rfl⟩
      have T := ecs_vertices_extreme i
      rw [←he] at T
      exact extremePoints_convexHull_subset T
  have E (i:ι) : ∃ j, ecsP j=p i := by
    change p i ∈ Set.range ecsP
    rw [←eq]
    exact Set.mem_range_self i
  choose e heq using E
  have hinj : Function.Injective e := fun i j H=>hp.injective (by rw [←heq i,←heq j,H])
  have hsurj : Function.Surjective e := by
    intro j
    obtain ⟨i,hi⟩ : ecsP j∈Set.range p := eq.symm ▸ Set.mem_range_self j
    exact ⟨i,ecsP_injective ((heq i).trans hi)⟩
  let e' := Equiv.ofBijective e ⟨hinj,hsurj⟩
  have hec := Fintype.card_congr e'
  have hb : baryCenter p = baryCenter ecsP := by
    unfold baryCenter
    rw [hec]
    exact Fintype.sum_equiv e' _ _ (fun i=>by rw [show ecsP (e' i)=p i from heq i])
  exact ecs_own_centroid_ne_zero (hb.symm.trans bc)

inductive StdAffineBuilt : Set E12→Prop
  | leaf (n : ℕ) (hn : 0<n) (p : Fin (n+1)→E12) :
      AffineIndependent ℝ p → baryCenter p∈ecsLattice →
      StdAffineBuilt (convexHull ℝ (Set.range p))
  | join (Q R : Set E12) (U V : Submodule ℝ E12) (t : E12) :
      Disjoint U V → (∀ x∈Q,x-t∈U) → (∀ x∈R,x-t∈V) →
      StdAffineBuilt Q → StdAffineBuilt R → StdAffineBuilt (convexHull ℝ (Q∪R))

theorem stdAffineBuilt_witness {S : Set E12} (h : StdAffineBuilt S) : hasLatticeNonvertexWitness S := by
  induction h with
  | leaf n hn p hp hl =>
    haveI : Nontrivial (Fin (n+1)) := ⟨0,⟨1,by omega⟩,by
      intro H
      have := congrArg Fin.val H
      simp at this⟩
    exact baryCenter_witness p hp hl
  | join Q R U V t hD hQ hR bQ bR hq hr =>
    obtain ⟨z,hz,x,hx,y,hy,hne,hs⟩ := hq
    exact ⟨z,hz,x,subset_convexHull ℝ _ (Or.inl hx),y,subset_convexHull ℝ _ (Or.inl hy),hne,hs⟩

theorem ecs_not_stdAffineBuilt : ¬StdAffineBuilt ecsSimplex := by
  intro H
  generalize E : ecsSimplex = S at H
  cases H with
  | leaf n hn p hp hl =>
    haveI : Nontrivial (Fin (n+1)) := ⟨0,⟨1,by omega⟩,by
      intro H
      have := congrArg Fin.val H
      simp at this⟩
    exact no_affine_simplex_with_integral_centroid p hp hl E.symm
  | join Q R U V t hD hQ hR bQ bR =>
    exact no_complementary_affine_split Q R U V t hD hQ hR E.symm
      (stdAffineBuilt_witness bQ) (stdAffineBuilt_witness bR)

#print axioms ecs_not_stdAffineBuilt
end OSP.CSS
