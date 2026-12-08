import CSS53Main
import CSS53CoordinateExact
namespace OSP.CSS53
open OSP.CSS

def direction : Space := ![0,1,-1]
noncomputable def fiberAnchor (P : Plane) : Space := ![-P.1,-P.1-P.2,0]

theorem quotient_fiber_is_line (P : Plane) (x : Space) :
    quotient x=P ↔ ∃ a : ℝ, x=fiberAnchor P+a • direction := by
  constructor
  · intro h
    refine ⟨-x 2,?_⟩
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change -x 0=P.1 at h₁
    change x 0-x 1-x 2=P.2 at h₂
    ext i
    fin_cases i <;> simp [fiberAnchor,direction] <;> linarith only [h₁,h₂]
  · rintro ⟨a,rfl⟩
    ext <;> simp [quotient,fiberAnchor,direction] <;> ring

theorem affine_line_missed (t b : ℝ) (ht : 0<t) (hb : 0≤b) (hlt : b<threshold t) :
    ∃ p d : Space, d≠0 ∧
      ∀ z∈spaceLattice, ∀ x∈tet t, ∀ a : ℝ, z+b•x ≠ p+a•d := by
  obtain ⟨P,hP⟩ := tri_below_not_cover t b ht hb hlt
  refine ⟨fiberAnchor P,direction,?_,?_⟩
  · intro h
    have H := congrFun h (1:Fin 3)
    norm_num [direction] at H
  · intro z hz x hx a h
    have hE := (quotient_fiber_is_line P (z+b•x)).2 ⟨a,h⟩
    have hz' : quotient z∈planeLattice := by
      rw [←quotient_lattice_exact]
      exact ⟨z,hz,rfl⟩
    have hx' : quotient x∈tri t := by
      rw [←quotient_tet_exact]
      exact ⟨x,hx,rfl⟩
    exact hP _ hz' _ hx' (by simpa using hE.symm)

noncomputable def coordinateLimit (t : ℝ) : ℝ := (t+2)/(2*t+1)

theorem coordinate_max_exact (t : ℝ) (ht : 1≤t) :
    (∀ i : Fin 3, radius (coordProjection i '' tet t)
      (spaceLattice.map (coordProjection i).toAddMonoidHom) ≤ coordinateLimit t) ∧
    radius (coordProjection 1 '' tet t)
      (spaceLattice.map (coordProjection 1).toAddMonoidHom)=coordinateLimit t := by
  constructor
  · intro i
    rw [coord_projection_lattice]
    exact coord_proj_bound t ht i
  · rw [coord_projection_lattice, coord_proj_body t (by linarith)]
    have hu : coordU t 1=1 := by simp [coordU]
    rw [hu]
    exact coord_one_radius t (by linarith)

theorem css53_affine_line_counterexample (t : ℝ) (ht : 1<t) :
    (∀ i : Fin 3, radius (coordProjection i '' tet t)
      (spaceLattice.map (coordProjection i).toAddMonoidHom) ≤ coordinateLimit t) ∧
    radius (coordProjection 1 '' tet t)
      (spaceLattice.map (coordProjection 1).toAddMonoidHom)=coordinateLimit t ∧
    radius (quotient '' tet t) (spaceLattice.map quotient.toAddMonoidHom)=threshold t ∧
    coordinateLimit t < threshold t ∧
    ∃ p d : Space, d≠0 ∧
      ∀ z∈spaceLattice, ∀ x∈tet t, ∀ a : ℝ, z+coordinateLimit t•x ≠ p+a•d := by
  obtain ⟨h1,h2⟩ := coordinate_max_exact t ht.le
  have hgap : coordinateLimit t<threshold t := explicit_gap t ht
  have hn : 0≤coordinateLimit t := by unfold coordinateLimit; positivity
  exact ⟨h1,h2,quotient_radius t (by linarith),hgap,
    affine_line_missed t _ (by linarith) hn hgap⟩

#print axioms css53_affine_line_counterexample
end OSP.CSS53
