import FranklReadout
import Mathlib.Data.Fintype.Prod

open Finset
namespace OSP.Frankl.ReadScheme

variable {P I β : Type*} (S : ReadScheme P I)

noncomputable def absentOrbit {k : ℕ}
    (data : β→I→Prop) (mark : β→Prop) (w : P→Fin k→β)
    (p : P) (i : I) : ℕ := by
  classical
  exact (univ.filter fun a : Fin k × ({q // q∈S.mask p i}→Fin k) =>
    ¬ S.Test data mark w ⟨p,i,a.1,a.2⟩).card

theorem absent_orbit_card {k : ℕ}
    (data : β→I→Prop) (mark : β→Prop) (w : P→Fin k→β) (p : P) (i : I) :
    S.absentOrbit data mark w p i =
      (by classical exact (univ.filter fun a : Fin k => ¬data (w p a) i).card) *
      (∏ q : {q // q∈S.mask p i},
        (by classical exact (univ.filter fun a : Fin k => ¬mark (w q.1 a)).card)) := by
  classical
  let A := {j : Fin k // ¬data (w p j) i}
  let B : {q // q∈S.mask p i}→Type := fun q => {j : Fin k // ¬mark (w q.1 j)}
  let E :=
    {a : Fin k × ({q // q∈S.mask p i}→Fin k) // ¬S.Test data mark w ⟨p,i,a.1,a.2⟩}
  let e : E ≃ A × (∀ q,B q) :=
    { toFun := fun a => ⟨⟨a.1.1, fun h => a.2 (Or.inl h)⟩,
        fun q => ⟨a.1.2 q,fun h => a.2 (Or.inr ⟨q,h⟩)⟩⟩
      invFun := fun b => ⟨⟨b.1.1,fun q => (b.2 q).1⟩, by
        intro h
        rcases h with h | ⟨q,hq⟩
        · exact b.1.2 h
        · exact (b.2 q).2 hq⟩
      left_inv := by
        intro a
        apply Subtype.ext
        rfl
      right_inv := by
        intro a
        rfl }
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_pi] at h
  simpa only [absentOrbit,E,A,B,Fintype.card_subtype] using h

#print axioms absent_orbit_card
end OSP.Frankl.ReadScheme
