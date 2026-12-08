import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

open Finset
namespace OSP.Frankl

/-- For each main pool and bit, a set of different mask pools. -/
structure ReadScheme (P I : Type*) where
  mask : P → I → Finset P
  main_not_mask : ∀ p i, p ∉ mask p i

namespace ReadScheme
variable {P I β : Type*} (S : ReadScheme P I)

abbrev Tape (k : ℕ) := P → Fin k → β
abbrev Coord (k : ℕ) := Σ p : P, Σ i : I, Fin k × ({q // q ∈ S.mask p i} → Fin k)

def Test {k : ℕ} (data : β → I → Prop) (mark : β → Prop)
    (w : P → Fin k → β) (o : S.Coord k) : Prop :=
  data (w o.1 o.2.2.1) o.2.1 ∨
    ∃ q : {q // q ∈ S.mask o.1 o.2.1}, mark (w q.1 (o.2.2.2 q))

theorem recover_bit {k : ℕ} {data : β → I → Prop} {mark : β → Prop}
    {w : P → Fin k → β} (hfree : ∀ p, ∃ j, ¬mark (w p j))
    (p : P) (i : I) (j : Fin k) :
    data (w p j) i ↔ ∀ f : {q // q ∈ S.mask p i} → Fin k,
      S.Test data mark w ⟨p,i,j,f⟩ := by
  constructor
  · intro h f
    exact Or.inl h
  · intro h
    choose sample hsample using hfree
    rcases h (fun q => sample q.1) with he | ⟨q,hq⟩
    · exact he
    · exact (hsample q.1 hq).elim

theorem test_sup [SemilatticeSup β] {k : ℕ}
    (data : β → I → Prop) (mark : β → Prop)
    (hdata : ∀ a b i, data (a⊔b) i ↔ data a i ∨ data b i)
    (hmark : ∀ a b, mark (a⊔b) ↔ mark a ∨ mark b)
    (u v : P → Fin k → β) (o : S.Coord k) :
    S.Test data mark (u ⊔ v) o ↔ S.Test data mark u o ∨ S.Test data mark v o := by
  simp only [Test,Pi.sup_apply,hdata,hmark,exists_or]
  tauto

noncomputable def Coord.permute [Fintype P] {k : ℕ} (σ : P → Equiv.Perm (Fin k)) :
    Equiv.Perm (S.Coord k) where
  toFun o := ⟨o.1,o.2.1,σ o.1 o.2.2.1,fun q => σ q.1 (o.2.2.2 q)⟩
  invFun o := ⟨o.1,o.2.1,(σ o.1).symm o.2.2.1,fun q => (σ q.1).symm (o.2.2.2 q)⟩
  left_inv := by rintro ⟨p,i,j,f⟩; simp
  right_inv := by rintro ⟨p,i,j,f⟩; simp

@[simp] theorem test_permute [Fintype P] {k : ℕ}
    (data : β → I → Prop) (mark : β → Prop)
    (w : P → Fin k → β) (o : S.Coord k) (σ : P → Equiv.Perm (Fin k)) :
    S.Test data mark (fun p j => w p (σ p j)) o ↔
      S.Test data mark w (Coord.permute S σ o) := Iff.rfl

/-- Realize a desired reading position change within each relevant pool. -/
theorem coord_transitive [Fintype P] [DecidableEq P] {k : ℕ}
    (p : P) (i : I) (j j' : Fin k)
    (f f' : {q // q ∈ S.mask p i} → Fin k) :
    ∃ σ : P → Equiv.Perm (Fin k),
      Coord.permute S σ ⟨p,i,j,f⟩ = ⟨p,i,j',f'⟩ := by
  let σ : P → Equiv.Perm (Fin k) := fun q =>
    if q=p then Equiv.swap j j'
    else if h : q∈S.mask p i then Equiv.swap (f ⟨q,h⟩) (f' ⟨q,h⟩)
    else Equiv.refl _
  refine ⟨σ,?_⟩
  have hp : σ p j=j' := by simp [σ]
  have hm (q : {q // q∈S.mask p i}) : σ q.1 (f q)=f' q := by
    have hn : q.1≠p := fun h => S.main_not_mask p i (by simpa only [h] using q.2)
    simp [σ,hn,q.2]
  change (⟨p,i,σ p j,fun q => σ q.1 (f q)⟩ : S.Coord k) = ⟨p,i,j',f'⟩
  rw [hp,funext hm]

end ReadScheme
#print axioms ReadScheme.coord_transitive
end OSP.Frankl
