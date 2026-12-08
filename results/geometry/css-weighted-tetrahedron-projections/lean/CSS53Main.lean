import CSS53Coordinates
namespace OSP.CSS53
open OSP.CSS
open scoped BigOperators

theorem coord_projection_lattice (i : Fin 3) :
    spaceLattice.map (coordProjection i).toAddMonoidHom=planeLattice := by
  ext p
  constructor
  · rintro ⟨x,⟨z,rfl⟩,rfl⟩
    exact ⟨(z (i.succAbove 0),z (i.succAbove 1)),rfl⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    let q : Fin 2→ℤ := ![a,b]
    let z : Fin 3→ℤ := i.insertNth 0 q
    refine ⟨zSpace z,⟨z,rfl⟩,?_⟩
    ext <;> simp [z,q,zSpace,zPlane,coordProjection]

theorem explicit_gap (t : ℝ) (ht : 1<t) :
    (t+2)/(2*t+1)<threshold t := by
  have h1 : 0<2*t+1 := by linarith
  have h2 : 0<1+t := by linarith
  unfold threshold
  apply (div_lt_iff₀ h1).2
  have he : (1/2+1/(1+t))*(2*t+1)-(t+2)=(t-1)/(2*(1+t)) := by
    field_simp
    ring
  have hp : 0<(t-1)/(2*(1+t)) := by positivity
  linarith only [he,hp]

def tetRays : Fin 4 → Space := tetVerts 1
noncomputable def tetInv (t : ℝ) : Fin 4 → ℝ := ![1,1,t⁻¹,t⁻¹]

lemma finite_scale_ranktwo (t : ℝ) (ht : 0<t) :
    ∃ aScale : ℝ, 0≤aScale ∧ MeetsEveryRankTwoFiber (tet t) aScale := by
  let A : Fin 4→ℕ := fun _=>1
  have hA : ∀ i,0<A i := fun _=>by decide
  have hc : ∀ i,0<tetInv t i := by intro i; fin_cases i <;> simp [tetInv,ht]
  have hrel : ∑ i,(A i:ℝ) • tetRays i=0 := by 
    have h0 : tetRays 0 = ![-1,-1,-1] := rfl
    have h1 : tetRays 1 = ![1,0,0] := rfl
    have h2 : tetRays 2 = ![0,1,0] := by ext j; fin_cases j <;> simp [tetRays,tetVerts]
    have h3 : tetRays 3 = ![0,0,1] := by ext j; fin_cases j <;> simp [tetRays,tetVerts]
    rw [Fin.sum_univ_four,h0,h1,h2,h3]
    ext j
    fin_cases j <;> norm_num [A]
  have hrep : (fun i => (tetInv t i)⁻¹ • tetRays i)=tetVerts t := by
    funext i
    fin_cases i <;> ext j <;> fin_cases j <;> simp [tetInv,tetRays,tetVerts]
  have hp (i : Fin 4) : tetRays i∈spaceLattice := by
    fin_cases i
    · exact ⟨![-1,-1,-1],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
    · exact ⟨![1,0,0],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
    · exact ⟨![0,1,0],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
    · exact ⟨![0,0,1],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
  have hs : Submodule.span ℝ (Set.range tetRays)=⊤ := by
    apply top_unique
    intro x _
    let V := Submodule.span ℝ (Set.range tetRays)
    have h₁ : tetRays 1∈V := Submodule.subset_span (Set.mem_range_self 1)
    have h₂ : tetRays 2∈V := Submodule.subset_span (Set.mem_range_self 2)
    have h₃ : tetRays 3∈V := Submodule.subset_span (Set.mem_range_self 3)
    have hh := V.add_mem (V.add_mem (V.smul_mem (x 0) h₁) (V.smul_mem (x 1) h₂))
      (V.smul_mem (x 2) h₃)
    have he : x 0 • tetRays 1 + x 1 • tetRays 2 + x 2 • tetRays 3=x := by
      ext j
      fin_cases j <;> simp [tetRays,tetVerts]
    rwa [he] at hh
  refine ⟨radiusScale A (tetInv t),radiusScale_nonneg _ _ hA hc,?_⟩
  intro f hf P
  obtain ⟨x,rfl⟩ := hf P
  obtain ⟨z,hz,y,hy,hyx⟩ := covers_from_positive_relation spaceLattice tetRays A (tetInv t)
    hp hA hc hs hrel x
  exact ⟨z,hz,y,by simpa [hrep,tet] using hy,(congrArg f hyx).symm⟩

theorem threshold_le_secondMinimum (t : ℝ) (ht : 0<t) :
    threshold t ≤ secondMinimum (tet t) := by
  unfold secondMinimum
  apply le_csInf (finite_scale_ranktwo t ht)
  rintro b ⟨hb,h⟩
  exact le_of_not_gt (fun hh => below_threshold_misses_rank_two_fiber t b ht hb hh h)

theorem css53_counterexample_family (t : ℝ) (ht : 1<t) :
    radius (quotient '' tet t) (spaceLattice.map quotient.toAddMonoidHom)=threshold t ∧
    threshold t ≤ secondMinimum (tet t) ∧
    ∀ i : Fin 3,
      radius (coordProjection i '' tet t) (spaceLattice.map (coordProjection i).toAddMonoidHom)
      ≤ (t+2)/(2*t+1) ∧ (t+2)/(2*t+1)<threshold t := by
  refine ⟨quotient_radius t (by linarith),threshold_le_secondMinimum t (by linarith),fun i => ?_⟩
  rw [coord_projection_lattice]
  exact ⟨coord_proj_bound t ht.le i,explicit_gap t ht⟩

theorem css53_counterexample_integral :
    radius (quotient '' tet 2) (spaceLattice.map quotient.toAddMonoidHom)=5/6 ∧
    (5/6:ℝ) ≤ secondMinimum (tet 2) ∧
    ∀ i : Fin 3, radius (coordProjection i '' tet 2)
      (spaceLattice.map (coordProjection i).toAddMonoidHom)≤4/5 := by
  obtain ⟨h1,h2,h3⟩ := css53_counterexample_family 2 (by norm_num)
  have h₀ : threshold 2 = (5:ℝ)/6 := by norm_num [threshold]
  exact ⟨h1.trans h₀, h₀ ▸ h2, fun i => by
    convert (h3 i).1 using 1 <;> norm_num⟩

#print axioms css53_counterexample_family
#print axioms css53_counterexample_integral
end OSP.CSS53
