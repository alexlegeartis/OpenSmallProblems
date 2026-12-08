import CSS53QuotientUpper
import Mathlib.Analysis.Convex.Topology
namespace OSP.CSS53
open OSP.CSS

/-- All rank-two lattice quotients, written in a lattice basis of their image.
The two conditions on f say its real rank is two and the image of ℤ³ is ℤ². -/
def quotientRadii (K : Set Space) : Set ℝ :=
  {s | ∃ f : Space →ₗ[ℝ] Plane, Function.Surjective f ∧
    spaceLattice.map f.toAddMonoidHom=planeLattice ∧
      s=radius (f '' K) (spaceLattice.map f.toAddMonoidHom)}

/-- Kannan–Lovász, *Covering minima and lattice-point-free convex bodies*
(1988): the rank-two covering minimum is the supremum of the radii of
the rational rank-two quotients. Choosing a basis of the quotient lattice
puts their image lattices in the above standard coordinates. -/
def KannanLovaszRankTwo : Prop :=
  ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    secondMinimum K = sSup (quotientRadii K)

theorem exact_rational_quotient_max (t : ℝ) (ht : 1≤t) :
    IsGreatest (quotientRadii (tet t)) (threshold t) := by
  refine ⟨⟨quotient,quotient_surjective,quotient_lattice_exact,
    (quotient_radius t (by linarith)).symm⟩, ?_⟩
  rintro _ ⟨f,hf,hl,rfl⟩
  exact universal_integral_quotient_radius_upper t ht f hf hl

theorem css53_full (hKL : KannanLovaszRankTwo) (t : ℝ) (ht : 1<t) :
    IsGreatest (quotientRadii (tet t)) (threshold t) ∧
    secondMinimum (tet t) = threshold t ∧
    (∀ i : Fin 3, radius (coordProjection i '' tet t)
      (spaceLattice.map (coordProjection i).toAddMonoidHom) ≤ coordinateLimit t) ∧
    radius (coordProjection 1 '' tet t)
      (spaceLattice.map (coordProjection 1).toAddMonoidHom)=coordinateLimit t ∧
    coordinateLimit t < secondMinimum (tet t) := by
  have hmax := exact_rational_quotient_max t ht.le
  have hμ : secondMinimum (tet t)=threshold t := by
    rw [hKL (tet t) ((Set.finite_range _).isCompact_convexHull ℝ)
      (convex_convexHull ℝ _) ⟨0,zero_interior_tet t (by linarith)⟩, hmax.csSup_eq]
  obtain ⟨hupper,hattain⟩ := coordinate_max_exact t ht.le
  exact ⟨hmax,hμ,hupper,hattain,by rw [hμ]; exact explicit_gap t ht⟩


/-- The covering-minimum identity includes the unweighted endpoint. -/
theorem css53_second_minimum (hKL : KannanLovaszRankTwo) (t : ℝ) (ht : 1≤t) :
    secondMinimum (tet t) = threshold t := by
  have hmax := exact_rational_quotient_max t ht
  rw [hKL (tet t) ((Set.finite_range _).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ⟨0,zero_interior_tet t (by linarith)⟩, hmax.csSup_eq]

#print axioms css53_second_minimum

#print axioms exact_rational_quotient_max
#print axioms css53_full
end OSP.CSS53
