import FugledeTijdeman

namespace OSP.Fuglede

theorem tiles_univ {G : Type*} [AddZeroClass G] :
    Tiles (Set.univ : Set G) := by
  let C : Set G := {0}
  refine ⟨C, ?_, ?_⟩
  · intro a b h
    have ha : (a.2 : G) = 0 := a.2.property
    have hb : (b.2 : G) = 0 := b.2.property
    change (a.1 : G) + (a.2 : G) = (b.1 : G) + (b.2 : G) at h
    rw [ha, hb, add_zero, add_zero] at h
    exact Prod.ext (Subtype.ext h) (Subtype.ext (ha.trans hb.symm))
  · intro z
    refine ⟨(⟨z, Set.mem_univ _⟩, ⟨0, rfl⟩), ?_⟩
    exact add_zero z

theorem tiles_of_subsingleton {G : Type*} [AddZeroClass G] [Subsingleton G]
    (A : Set G) (hA : A.Nonempty) : Tiles A := by
  obtain ⟨x, hx⟩ := hA
  have h : A = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
  rw [h]
  exact tiles_univ

theorem tiles_zmod_one (A : Set (ZMod 1)) (hA : A.Nonempty) : Tiles A :=
  tiles_of_subsingleton A hA

theorem tiles_prod_iff_tiles_projection_proved {H P : Type*} [AddCommGroup H]
    [AddCommGroup P] [Finite H] [Finite P]
    (A : Set (H × P)) (hproj : Set.InjOn Prod.fst A)
    {p : ℕ} (hp : p.Prime) (a : ℕ) (hsize : ¬ p ∣ Nat.card A)
    (hcop : (Nat.card H).Coprime (p ^ a)) (hzero : ∀ x : P, p ^ a • x = 0) :
    Tiles A ↔ Tiles (Prod.fst '' A) :=
  tiles_prod_iff_tiles_projection A hproj hp a hsize hcop hzero (tijdemanDilation_proved _)

#print axioms OSP.Fuglede.tiles_zmod_one
#print axioms OSP.Fuglede.tiles_prod_iff_tiles_projection_proved
end OSP.Fuglede
