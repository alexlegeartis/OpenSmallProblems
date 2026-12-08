import CSS53Triangle
namespace OSP.CSS53
open OSP.CSS

abbrev Space := Fin 3 → ℝ
def zSpace : (Fin 3 → ℤ) →+ Space where
  toFun z := fun i=>z i
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
def spaceLattice : AddSubgroup Space := zSpace.range

def tetVerts (t : ℝ) : Fin 4 → Space :=
  ![![-1,-1,-1],![1,0,0],![0,t,0],![0,0,t]]
def tet (t : ℝ) : Set Space := convexHull ℝ (Set.range (tetVerts t))

def quotient : Space →ₗ[ℝ] Plane where
  toFun x := (-x 0, x 0-x 1-x 2)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp [smul_eq_mul] <;> ring

def quotientZ : (Fin 3→ℤ) →+ (ℤ×ℤ) where
  toFun x := (-x 0, x 0-x 1-x 2)
  map_zero' := by simp
  map_add' a b := by ext <;> simp <;> ring

lemma quotient_commutes (z : Fin 3→ℤ) : quotient (zSpace z)=zPlane (quotientZ z) := by
  ext <;> simp [quotient,quotientZ,zPlane,zSpace]

theorem quotient_surjective : Function.Surjective quotient := by
  rintro ⟨a,b⟩
  refine ⟨![-a,-a-b,0],?_⟩
  ext <;> simp [quotient]

theorem quotientZ_surjective : Function.Surjective quotientZ := by
  rintro ⟨a,b⟩
  refine ⟨![-a,-a-b,0],?_⟩
  ext <;> simp [quotientZ]

theorem quotient_lattice_exact : spaceLattice.map quotient.toAddMonoidHom = planeLattice := by
  ext z
  constructor
  · rintro ⟨x,⟨a,rfl⟩,rfl⟩
    exact ⟨quotientZ a,(quotient_commutes a).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨a,rfl⟩ := quotientZ_surjective q
    exact ⟨zSpace a,⟨a,rfl⟩,quotient_commutes a⟩

theorem quotient_tet_exact (t : ℝ) : quotient '' tet t = tri t := by
  unfold tet tri
  rw [LinearMap.image_convexHull,←Set.range_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1, by simp [quotient,tetVerts,triVerts]⟩
    · exact ⟨0, by simp [quotient,tetVerts,triVerts]⟩
    · exact ⟨2, by simp [quotient,tetVerts,triVerts]⟩
    · exact ⟨2, by simp [quotient,tetVerts,triVerts]⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1, by simp [quotient,tetVerts,triVerts]⟩
    · exact ⟨0, by simp [quotient,tetVerts,triVerts]⟩
    · exact ⟨2, by simp [quotient,tetVerts,triVerts]⟩

def MeetsEveryRankTwoFiber (K : Set Space) (aScale : ℝ) : Prop :=
  ∀ f : Space →ₗ[ℝ] Plane, Function.Surjective f → ∀ p : Plane,
    ∃ z∈spaceLattice, ∃ x∈K, f (z+aScale • x)=p

noncomputable def secondMinimum (K : Set Space) : ℝ :=
  sInf {aScale : ℝ | 0≤aScale ∧ MeetsEveryRankTwoFiber K aScale}

theorem below_threshold_misses_rank_two_fiber (t aScale : ℝ) (ht : 0<t)
    (ha : 0≤aScale) (hlt : aScale<threshold t) :
    ¬ MeetsEveryRankTwoFiber (tet t) aScale := by
  intro h
  obtain ⟨P,hn⟩ := tri_below_not_cover t aScale ht ha hlt
  obtain ⟨z,hz,x,hx,he⟩ := h quotient quotient_surjective P
  have hz' : quotient z∈planeLattice := by
    rw [←quotient_lattice_exact]
    exact ⟨z,hz,rfl⟩
  have hx' : quotient x∈tri t := by
    rw [←quotient_tet_exact]
    exact ⟨x,hx,rfl⟩
  apply hn (quotient z) hz' (quotient x) hx'
  simpa using he.symm

theorem quotient_radius (t : ℝ) (ht : 0<t) :
    radius (quotient '' tet t) (spaceLattice.map quotient.toAddMonoidHom) = threshold t := by
  rw [quotient_tet_exact,quotient_lattice_exact,tri_radius t ht]

#print axioms quotient_radius
#print axioms below_threshold_misses_rank_two_fiber
end OSP.CSS53
