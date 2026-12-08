import CSS53Quotient
namespace OSP.CSS53
open OSP.CSS
open scoped BigOperators

def stdRays : Fin 3 → Plane := ![(-1,-1),(1,0),(0,1)]

def pairCoverBody (u v : ℝ) : Set Plane :=
  convexHull ℝ (Set.range (fun i : Fin 3 => (![1,u,v] : Fin 3→ℝ) i • stdRays i))

lemma ray_sum : ∑ i : Fin 3, (1:ℝ) • stdRays i = 0 := by
  ext <;> simp [stdRays,Fin.sum_univ_three]

lemma ray_span : Submodule.span ℝ (Set.range stdRays)=⊤ := by
  apply top_unique
  rintro ⟨x,y⟩ _
  have hx : stdRays 1 ∈ Submodule.span ℝ (Set.range stdRays) :=
    Submodule.subset_span (Set.mem_range_self 1)
  have hy : stdRays 2 ∈ Submodule.span ℝ (Set.range stdRays) :=
    Submodule.subset_span (Set.mem_range_self 2)
  have H := Submodule.add_mem _ (Submodule.smul_mem _ x hx) (Submodule.smul_mem _ y hy)
  simpa [stdRays,smul_eq_mul] using H

lemma ray_integral (i : Fin 3) : stdRays i∈planeLattice := by
  fin_cases i
  · exact ⟨(-1,-1),by simp [stdRays,zPlane]⟩
  · exact ⟨(1,0),by simp [stdRays,zPlane]⟩
  · exact ⟨(0,1),by simp [stdRays,zPlane]⟩

noncomputable def coefs (u v : ℝ) : Fin 3→ℝ := ![1,u⁻¹,v⁻¹]

lemma pairCoverBody_repr (u v : ℝ) :
    pairCoverBody u v =
    convexHull ℝ (Set.range (fun i => (coefs u v i)⁻¹ • stdRays i)) := by
  unfold pairCoverBody
  congr 1
  apply congrArg Set.range
  funext i
  fin_cases i <;> simp [coefs]

theorem pairCoverBody_le (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    radius (pairCoverBody u v) planeLattice ≤ (u+v+1)/(u*v+u+v) := by
  let A : Fin 3→ℕ := fun _ => 1
  have hA : ∀ i,0<A i := fun _ => by decide
  have hc : ∀ i,0<coefs u v i := by
    intro i
    fin_cases i <;> simp [coefs,hu,hv]
  have hrel : ∑ i,(A i:ℝ) • stdRays i=0 := by simpa [A] using ray_sum
  rw [pairCoverBody_repr]
  have h := radius_le_from_positive_relation planeLattice stdRays A (coefs u v) ray_integral
    hA hc ray_span hrel
  have heap : radiusScale A (coefs u v) = (u+v+1)/(u*v+u+v) := by
    simp [radiusScale,A,coefs,Fin.sum_univ_three]
    field_simp
    ring
  rwa [heap] at h

lemma zero_pairCoverBody (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    (0:Plane) ∈ pairCoverBody u v := by
  let D : ℝ := u*v+u+v
  have hD : 0<D := by dsimp [D]; positivity
  let w : Fin 3→ℝ := ![u*v/D,v/D,u/D]
  let p : Fin 3→Plane := fun i => (![1,u,v] : Fin 3→ℝ) i • stdRays i
  have hw (i : Fin 3) : 0≤w i := by fin_cases i <;> simp [w,div_nonneg,mul_nonneg,hu.le,hv.le,hD.le]
  have hsum : ∑ i,w i=1 := by simp [w,Fin.sum_univ_three]; field_simp; dsimp [D]; ring
  have hz : ∑ i,w i • p i=(0:Plane) := by
    ext <;> simp [Fin.sum_univ_three,w,p,stdRays,smul_eq_mul] <;> ring
  rw [←hz]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hsum
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

def coordProjection (i : Fin 3) : Space →ₗ[ℝ] Plane where
  toFun x := (x (i.succAbove 0), x (i.succAbove 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordU (t : ℝ) (i : Fin 3) : ℝ := if i=0 then t else 1
def coordV (t : ℝ) (_i : Fin 3) : ℝ := t

theorem coord_proj_body (t : ℝ) (ht : 0<t) (i : Fin 3) :
    coordProjection i '' tet t = pairCoverBody (coordU t i) (coordV t i) := by
  have hU : 0<coordU t i := by unfold coordU; split <;> positivity
  have hV : 0<coordV t i := by simpa [coordV] using ht
  have h0 := zero_pairCoverBody _ _ hU hV
  unfold tet
  rw [LinearMap.image_convexHull,←Set.range_comp]
  have he : Set.range (⇑(coordProjection i) ∘ tetVerts t) =
    insert (0:Plane) (Set.range (fun j : Fin 3 =>
      (![1,coordU t i,coordV t i] : Fin 3→ℝ) j • stdRays j)) := by
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases i <;> fin_cases j
      · exact Or.inr ⟨0, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inl (by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ])
      · exact Or.inr ⟨1, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inr ⟨2, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inr ⟨0, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inr ⟨1, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inl (by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ])
      · exact Or.inr ⟨2, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inr ⟨0, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inr ⟨1, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inr ⟨2, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · exact Or.inl (by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ])
    · rintro (rfl | ⟨j,rfl⟩)
      · fin_cases i
        · exact ⟨1, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨2, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨3, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
      · fin_cases i <;> fin_cases j
        · exact ⟨0, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨2, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨3, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨0, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨1, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨3, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨0, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨1, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
        · exact ⟨2, by simp [coordProjection,tetVerts,coordU,coordV,stdRays,Fin.succAbove,Fin.castSucc,Fin.succ]⟩
  rw [he]
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro p (rfl | hp)
    · exact h0
    · exact subset_convexHull ℝ _ hp
  · exact convexHull_mono (Set.subset_insert _ _)

theorem coord_proj_bound (t : ℝ) (ht : 1≤t) (i : Fin 3) :
    radius (coordProjection i '' tet t) planeLattice ≤ (t+2)/(2*t+1) := by
  rw [coord_proj_body t (by linarith) i]
  have h1 : 0<coordU t i := by unfold coordU; split <;> linarith
  have h2 : 0<coordV t i := by dsimp [coordV]; linarith
  apply (pairCoverBody_le _ _ h1 h2).trans
  simp only [coordU,coordV,ite_self]
  split
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have ht' : 0≤t-1 := by linarith
    nlinarith only [mul_nonneg ht' (show 0≤ t^2+t+1 by positivity)]
  · ring_nf
    rfl

#print axioms coord_proj_bound
end OSP.CSS53
