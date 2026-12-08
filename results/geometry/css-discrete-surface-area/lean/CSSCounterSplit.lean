import CSSCounterExtreme
namespace OSP.CSS
open scoped BigOperators
open Finset

abbrev E12 := Fin 12→ℝ

def hasLatticeNonvertexWitness (S : Set E12) : Prop :=
  ∃ q∈ecsLattice, ∃ x∈S, ∃ y∈S, x≠q ∧ q∈openSegment ℝ x y

theorem no_complementary_affine_split (Q R : Set E12) (U V : Submodule ℝ E12) (t : E12)
    (hd : Disjoint U V) (hQ : ∀ x∈Q,x-t∈U) (hR : ∀ y∈R,y-t∈V)
    (he : convexHull ℝ (Q∪R)=ecsSimplex)
    (hwQ : hasLatticeNonvertexWitness Q) (hwR : hasLatticeNonvertexWitness R) : False := by
  classical
  have qsub : Q⊆ecsSimplex := fun x hx=>he ▸ subset_convexHull ℝ _ (Or.inl hx)
  have rsub : R⊆ecsSimplex := fun x hx=>he ▸ subset_convexHull ℝ _ (Or.inr hx)
  have W {S : Set E12} (hS : S⊆ecsSimplex) (w : hasLatticeNonvertexWitness S) :
      ∃ x∈S, ∃ y∈S, x≠0 ∧ (0:E12)∈openSegment ℝ x y := by
    obtain ⟨q,hq,x,hx,y,hy,hn,hseg⟩ := w
    have hmem : q∈ecsSimplex := (convex_convexHull _ _).openSegment_subset (hS hx) (hS hy) hseg
    have Eq : q=0 := (ecs_terminal_forward q hmem hq).resolve_right (by
      rintro ⟨i,rfl⟩
      exact hn ((mem_extremePoints_iff_left.mp (ecs_vertices_extreme i)).2 x (hS hx) y (hS hy) hseg))
    subst q
    exact ⟨x,hx,y,hy,hn,hseg⟩
  obtain ⟨x,hx,y,hy,hxn,hxy⟩ := W qsub hwQ
  obtain ⟨a,ha,b,hb,han,hab⟩ := W rsub hwR
  have center_mem (S : Set E12) (K : Submodule ℝ E12)
      (hS : ∀ x∈S,x-t∈K) (x y : E12) (hx : x∈S) (hy : y∈S)
      (h : (0:E12)∈openSegment ℝ x y) : -t∈K := by
    obtain ⟨r,s,_,_,hrs,hxy⟩ := h
    have H := K.add_mem (K.smul_mem r (hS x hx)) (K.smul_mem s (hS y hy))
    rwa [smul_sub,smul_sub,sub_add_sub_comm,hxy,←add_smul,hrs,one_smul,zero_sub] at H
  have hcenter : -t=0 := Submodule.disjoint_def.mp hd _ (center_mem Q U hQ x y hx hy hxy)
    (center_mem R V hR a b ha hb hab)
  have ht : t=0 := neg_eq_zero.mp hcenter
  subst t
  simp only [sub_zero] at hQ hR
  have hvert (i : Fin 13) : ecsP i∈U ∨ ecsP i∈V := by
    have H := ecs_vertices_extreme i
    rw [←he] at H
    rcases extremePoints_convexHull_subset H with H|H
    · exact Or.inl (hQ _ H)
    · exact Or.inr (hR _ H)
  have nonzero (i:Fin 13) : ecsP i≠0 := fun h=>ecs_zero_not_vertex ⟨i,h⟩
  have hn (i : Fin 13) : ¬ (ecsP i∈U ∧ ecsP i∈V) :=
    fun ⟨hu,hv⟩ => nonzero i (Submodule.disjoint_def.mp hd _ hu hv)
  have someU : ∃ i : Fin 13,ecsP i∈U := by
    by_contra! h
    have Psub : ecsSimplex⊆V := convexHull_min (by rintro _ ⟨i,rfl⟩; exact (hvert i).resolve_left (h i)) (Submodule.convex _)
    exact hxn (Submodule.disjoint_def.mp hd _ (hQ x hx) (Psub (qsub hx)))
  have someV : ∃ i : Fin 13,ecsP i∈V := by
    by_contra! h
    have Psub : ecsSimplex⊆U := convexHull_min (by rintro _ ⟨i,rfl⟩; exact (hvert i).resolve_right (h i)) (Submodule.convex _)
    exact han (Submodule.disjoint_def.mp hd _ (Psub (rsub ha)) (hR a ha))
  let u (i : Fin 13) : ℝ := if ecsP i∈U then ecsA i else 0
  let v (i : Fin 13) : ℝ := if ecsP i∈V then ecsA i else 0
  let Z (w : Fin 13→ℝ) := ∑ i,w i • ecsP i
  have zu : Z u∈U := U.sum_mem (fun i _=>by
    by_cases H:ecsP i∈U
    · exact U.smul_mem _ H
    · simp [u,H])
  have zv : Z v∈V := V.sum_mem (fun i _=>by
    by_cases H:ecsP i∈V
    · exact V.smul_mem _ H
    · simp [v,H])
  have ha' (i : Fin 13) : u i+v i=(ecsA i:ℝ) := by
    rcases hvert i with H|H
    · have B : ecsP i∉V := fun h=>hn i ⟨H,h⟩
      simp [u,v,H,B]
    · have B : ecsP i∉U := fun h=>hn i ⟨h,H⟩
      simp [u,v,H,B]
  have hz : Z u+Z v=0 := by
    unfold Z
    rw [←Finset.sum_add_distrib]
    simp_rw [←add_smul,ha']
    ext j
    rw [ecs_combination_apply]
    have a0 : ecsA 0=1 := by decide
    simp [a0]
  have z0 : Z u=0 := by
    apply Submodule.disjoint_def.mp hd _ zu
    have H : Z u=-Z v := eq_neg_of_add_eq_zero_left hz
    rw [H]
    exact V.neg_mem zv
  obtain ⟨i,hi⟩ := someU
  obtain ⟨j,hj⟩ := someV
  have ui : 0<u i := by
    simpa [u,hi] using (show (0:ℝ)<ecsA i by exact_mod_cast ecsA_pos i)
  have uj : u j=0 := by
    have H : ecsP j∉U := fun h=>hn j ⟨h,hj⟩
    simp [u,H]
  have prop (k : Fin 13) : u k=u 0*(ecsA k:ℝ) := by
    refine Fin.cases ?_ (fun l=>ecs_relation_coeffs u z0 l) k
    have a0 : ecsA 0=1 := by decide
    simp [a0]
  have haJ : (0:ℝ)<ecsA j := by exact_mod_cast ecsA_pos j
  have Q0 : u 0=0 := (mul_eq_zero.mp ((prop j).symm.trans uj)).resolve_right haJ.ne'
  rw [prop i,Q0,zero_mul] at ui
  exact (lt_irrefl _ ui)

#print axioms no_complementary_affine_split
end OSP.CSS
