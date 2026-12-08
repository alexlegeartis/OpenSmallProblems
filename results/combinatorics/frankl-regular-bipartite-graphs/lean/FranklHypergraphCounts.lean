import FranklHypergraph
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Function
open scoped BigOperators
namespace OSP.Frankl.ReadScheme
noncomputable section

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β]
variable (S : ReadScheme P I) {k : ℕ}

def ClosureInvariant (U : Finset (Finset (S.Coord k))) : Prop :=
  ∀ (σ : P→Equiv.Perm (Fin k)) (B : Finset (S.Coord k)), B∈U →
    B.map (Coord.permute S σ).symm.toEmbedding ∈ U

theorem edge_permute_eq (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    (σ : P→Equiv.Perm (Fin k)) (w : OutTape (k:=k) m) :
    S.edge data mark m (tapePermute m σ w) =
      (S.edge data mark m w).map (Coord.permute S σ).symm.toEmbedding := by
  ext o
  obtain ⟨x,rfl⟩ := (Coord.permute S σ).symm.surjective o
  rw [Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  exact S.permute_incidence data mark m σ w x

theorem unionClosure_invariant (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ) :
    S.ClosureInvariant (UnionClosure (S.edge data mark m (k:=k))) := by
  intro σ B hB
  obtain ⟨E,rfl⟩ := mem_unionClosure.mp hB
  refine mem_unionClosure.mpr ⟨E.image (tapePermute m σ),?_⟩
  ext o
  simp only [mem_unionOf,mem_image,mem_map_equiv,Equiv.symm_symm]
  constructor
  · rintro ⟨u,⟨w,hw,rfl⟩,ho⟩
    refine ⟨w,hw,?_⟩
    rw [S.edge_permute_eq] at ho
    exact mem_map_equiv.mp ho
  · rintro ⟨w,hw,ho⟩
    refine ⟨tapePermute m σ w,⟨w,hw,rfl⟩,?_⟩
    rw [S.edge_permute_eq]
    exact mem_map_equiv.mpr ho

def countAbsent (U : Finset (Finset (S.Coord k))) (o : S.Coord k) : ℕ :=
  (U.filter (fun B => o∉B)).card

theorem count_absent_within_orbit {U : Finset (Finset (S.Coord k))} (hU : S.ClosureInvariant U)
    (p : P) (i : I) (j j' : Fin k) (f f' : {q // q∈S.mask p i}→Fin k) :
    S.countAbsent U ⟨p,i,j,f⟩ = S.countAbsent U ⟨p,i,j',f'⟩ := by
  classical
  obtain ⟨σ,hσ⟩ := S.coord_transitive p i j' j f' f
  let π := Coord.permute S σ
  have hB : U.image (fun B => B.map π.symm.toEmbedding) = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro B hB
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
      exact hU σ A hA
    · rw [card_image_of_injective _ (map_injective π.symm.toEmbedding)]
  apply card_bij (fun B _ => B.map π.symm.toEmbedding)
  · intro B hb
    refine mem_filter.mpr ⟨hU σ _ (mem_filter.mp hb).1,?_⟩
    rw [mem_map_equiv,Equiv.symm_symm]
    exact hσ ▸ (mem_filter.mp hb).2
  · intro A _ B _ he
    exact map_injective _ he
  · intro B hb
    have hBi : B∈U.image (fun B => B.map π.symm.toEmbedding) := hB.symm ▸ (mem_filter.mp hb).1
    obtain ⟨A,hA,he⟩ := mem_image.mp hBi
    refine ⟨A,mem_filter.mpr ⟨hA,?_⟩,he⟩
    have hn := (mem_filter.mp hb).2
    rw [← he,mem_map_equiv,Equiv.symm_symm] at hn
    exact hσ ▸ hn

def orbitAbsentSet (B : Finset (S.Coord k)) (p : P) (i : I) :
    Finset (Fin k × ({q // q∈S.mask p i}→Fin k)) :=
  univ.filter (fun x => (⟨p,i,x⟩ : S.Coord k)∉B)

/-- Exact orbit averaging with no nonempty denominators required. -/
theorem orbit_average_count {U : Finset (Finset (S.Coord k))} (hU : S.ClosureInvariant U)
    (p : P) (i : I) (x : Fin k × ({q // q∈S.mask p i}→Fin k)) :
    (∑ B∈U, (S.orbitAbsentSet B p i).card) =
      Fintype.card (Fin k × ({q // q∈S.mask p i}→Fin k)) * S.countAbsent U ⟨p,i,x⟩ := by
  classical
  calc
    _ = ∑ B∈U, ∑ y : (Fin k × ({q // q∈S.mask p i}→Fin k)),
        if (⟨p,i,y⟩ : S.Coord k)∉B then 1 else 0 := by
      apply sum_congr rfl
      intro B _
      exact (sum_boole (R:=ℕ) _ univ).symm
    _ = ∑ y : (Fin k × ({q // q∈S.mask p i}→Fin k)), ∑ B∈U,
        if (⟨p,i,y⟩ : S.Coord k)∉B then 1 else 0 := sum_comm
    _ = ∑ _y : (Fin k × ({q // q∈S.mask p i}→Fin k)), S.countAbsent U ⟨p,i,x⟩ := by
      apply sum_congr rfl
      intro y _
      rw [sum_boole (R:=ℕ)]
      exact S.count_absent_within_orbit hU p i y.1 x.1 y.2 x.2
    _ = _ := by simp [nsmul_eq_mul]

theorem orbit_absent_edge (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    (w : OutTape (k:=k) m) (p : P) (i : I) :
    (S.orbitAbsentSet (S.edge data mark m w) p i).card = S.absentOrbit data mark w.val p i := by
  classical
  unfold orbitAbsentSet absentOrbit
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_edge]

#print axioms unionClosure_invariant
#print axioms orbit_average_count
end
end OSP.Frankl.ReadScheme
