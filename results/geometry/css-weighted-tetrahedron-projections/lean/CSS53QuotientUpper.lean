import CSS53Universal
namespace OSP.CSS53
open OSP.CSS
open scoped BigOperators

lemma rays_entries : tetRays 0=(![-1,-1,-1]:Space) ∧
    tetRays 1=(![1,0,0]:Space) ∧ tetRays 2=(![0,1,0]:Space) ∧ tetRays 3=(![0,0,1]:Space) := by
  repeat' constructor
  all_goals ext j; fin_cases j <;> simp [tetRays,tetVerts]

lemma rays_sum : ∑ i : Fin 4, tetRays i=0 := by
  obtain ⟨h0,h1,h2,h3⟩ := rays_entries
  rw [Fin.sum_univ_four,h0,h1,h2,h3]
  ext j
  fin_cases j <;> norm_num

lemma rays_integral (i : Fin 4) : tetRays i∈spaceLattice := by
  fin_cases i
  · exact ⟨![-1,-1,-1],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
  · exact ⟨![1,0,0],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
  · exact ⟨![0,1,0],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩
  · exact ⟨![0,0,1],by ext j; fin_cases j <;> simp [zSpace,tetRays,tetVerts]⟩

lemma rays_span : Submodule.span ℝ (Set.range tetRays)=⊤ := by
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

noncomputable def tetBary (t : ℝ) (x : Space) : Fin 4→ℝ :=
  let a := (1-x 0-x 1/t-x 2/t)/(2+2/t)
  ![a,x 0+a,(x 1+a)/t,(x 2+a)/t]

lemma tetBary_continuous (t : ℝ) (i : Fin 4) : Continuous (fun x => tetBary t x i) := by
  fin_cases i <;> simp only [tetBary,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    fun_prop

lemma tet_sum_formula (t : ℝ) (w : Fin 4→ℝ) :
    (∑ i,w i • tetVerts t i) = ![-w 0+w 1,-w 0+t*w 2,-w 0+t*w 3] := by
  rw [Fin.sum_univ_four]
  have h2 : tetVerts t 2 = (![0,t,0]:Space) := by ext j; fin_cases j <;> simp [tetVerts]
  have h3 : tetVerts t 3 = (![0,0,t]:Space) := by ext j; fin_cases j <;> simp [tetVerts]
  rw [h2,h3]
  ext j
  fin_cases j <;> simp [tetVerts] <;> ring

lemma zero_interior_tet (t : ℝ) (ht : 0<t) : (0:Space)∈ interior (tet t) := by
  let U : Set Space := {x | ∀ i,0<tetBary t x i}
  have hU : IsOpen U := by
    have he : U = ⋂ i : Fin 4, {x : Space | tetBary t x i∈Set.Ioi 0} := by
      ext x; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (tetBary_continuous t i))
  have h0 : (0:Space) ∈ U := by
    intro i
    fin_cases i <;> simp [tetBary] <;> positivity
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds h0) ?_)
  intro x hx
  have hD : 0<2+2/t := by positivity
  let a := (1-x 0-x 1/t-x 2/t)/(2+2/t)
  have ha : a*(2+2/t)=1-x 0-x 1/t-x 2/t := div_mul_cancel₀ _ hD.ne'
  have hS : ∑ i,tetBary t x i=1 := by
    rw [Fin.sum_univ_four]
    change a+(x 0+a)+(x 1+a)/t+(x 2+a)/t=1
    simp only [div_eq_mul_inv] at ha ⊢
    linarith only [ha]
  have he : (∑ i,tetBary t x i • tetVerts t i)=x := by
    rw [tet_sum_formula]
    ext j
    fin_cases j <;> simp [tetBary] <;> field_simp <;> ring
  rw [← he]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hx i).le) hS
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

lemma indexed_quad_cover (K : Set Plane) (hK : Convex ℝ K) (hz : (0:Plane)∈K)
    (q : Fin 4→Plane) (t : ℝ) (ht : 1≤t)
    (qint : ∀ i,q i∈planeLattice) (hsum : ∑ i,q i=0)
    (hspan : Submodule.span ℝ (Set.range q)=⊤)
    (h0 : q 0∈K) (h1 : q 1∈K) (h2 : t•q 2∈K) (h3 : t•q 3∈K) :
    CoversAt K (threshold t) := by
  have hrepl : (![q 0,q 1,q 2,q 3] : Fin 4→Plane)=q := by funext j; fin_cases j <;> rfl
  exact weighted_quad_cover K hK hz (q 0) (q 1) (q 2) (q 3) t ht
    (qint 0) (qint 1) (qint 2) (qint 3) (by simpa only [Fin.sum_univ_four] using hsum)
    (by rwa [hrepl]) h0 h1 h2 h3

def quotientVertices (f : Space→ₗ[ℝ] Plane) : Fin 4→Plane := f ∘ tetRays

lemma quotientVertices_span (f : Space→ₗ[ℝ] Plane) (hf : Function.Surjective f) :
    Submodule.span ℝ (Set.range (quotientVertices f))=⊤ := by
  unfold quotientVertices
  rw [Set.range_comp,←Submodule.map_span,rays_span,Submodule.map_top,LinearMap.range_eq_top.mpr hf]

lemma quotientVertices_sum (f : Space→ₗ[ℝ] Plane) : ∑ i,quotientVertices f i=0 := by
  change ∑ i,f (tetRays i)=0
  rw [←map_sum,rays_sum,map_zero]

lemma quotientVertices_integral (f : Space→ₗ[ℝ] Plane)
    (hl : spaceLattice.map f.toAddMonoidHom=planeLattice) (i : Fin 4) :
    quotientVertices f i∈planeLattice := by
  rw [←hl]
  exact ⟨tetRays i,rays_integral i,rfl⟩

lemma quotientVertices_member (t : ℝ) (f : Space→ₗ[ℝ] Plane) (i : Fin 4)
    (c : ℝ) (h : tetVerts t i=c•tetRays i) : c•quotientVertices f i∈f '' tet t := by
  refine ⟨tetVerts t i,subset_convexHull ℝ _ (Set.mem_range_self i),?_⟩
  rw [h,map_smul]
  rfl

lemma tet_short0 (t : ℝ) : tetVerts t 0=tetRays 0 := by ext j; fin_cases j <;> simp [tetVerts,tetRays]
lemma tet_short1 (t : ℝ) : tetVerts t 1=tetRays 1 := by ext j; fin_cases j <;> simp [tetVerts,tetRays]

lemma quotientVertices_short (t : ℝ) (f : Space→ₗ[ℝ] Plane) (i : Fin 4)
    (h : tetVerts t i=tetRays i) : quotientVertices f i∈f '' tet t := by
  refine ⟨tetVerts t i,subset_convexHull ℝ _ (Set.mem_range_self i),?_⟩
  exact congrArg f h

lemma quotientVertices_mem0 (t : ℝ) (f : Space→ₗ[ℝ] Plane) :
    quotientVertices f 0∈f '' tet t :=
  quotientVertices_short t f 0 (tet_short0 t)

lemma quotientVertices_mem1 (t : ℝ) (f : Space→ₗ[ℝ] Plane) :
    quotientVertices f 1∈f '' tet t :=
  quotientVertices_short t f 1 (tet_short1 t)

lemma quotientVertices_mem2 (t : ℝ) (f : Space→ₗ[ℝ] Plane) :
    t•quotientVertices f 2∈f '' tet t :=
  quotientVertices_member t f 2 t (by ext j; fin_cases j <;> simp [tetVerts,tetRays])

lemma quotientVertices_mem3 (t : ℝ) (f : Space→ₗ[ℝ] Plane) :
    t•quotientVertices f 3∈f '' tet t :=
  quotientVertices_member t f 3 t (by ext j; fin_cases j <;> simp [tetVerts,tetRays])

theorem universal_integral_quotient_cover (t : ℝ) (ht : 1≤t) (f : Space→ₗ[ℝ] Plane)
    (hf : Function.Surjective f) (hl : spaceLattice.map f.toAddMonoidHom=planeLattice) :
    CoversAt (f '' tet t) (threshold t) := by
  have hK : Convex ℝ (f '' tet t) := (convex_convexHull ℝ _).linear_image f
  have hz : (0:Plane)∈f '' tet t :=
    ⟨0,interior_subset (zero_interior_tet t (by linarith)),map_zero f⟩
  exact indexed_quad_cover _ hK hz _ t ht (quotientVertices_integral f hl)
    (quotientVertices_sum f) (quotientVertices_span f hf)
    (quotientVertices_mem0 t f) (quotientVertices_mem1 t f)
    (quotientVertices_mem2 t f) (quotientVertices_mem3 t f)

theorem universal_integral_quotient_radius_upper (t : ℝ) (ht : 1≤t) (f : Space→ₗ[ℝ] Plane)
    (hf : Function.Surjective f) (hl : spaceLattice.map f.toAddMonoidHom=planeLattice) :
    radius (f '' tet t) (spaceLattice.map f.toAddMonoidHom)≤threshold t := by
  rw [hl]
  unfold radius
  apply csInf_le ⟨0,fun _ h=>h.1⟩
  exact ⟨by unfold threshold; positivity,universal_integral_quotient_cover t ht f hf hl⟩

#print axioms universal_integral_quotient_radius_upper
end OSP.CSS53
