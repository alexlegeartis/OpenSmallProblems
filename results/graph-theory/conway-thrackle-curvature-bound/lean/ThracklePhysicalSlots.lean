import ThrackleRegular

namespace OSP.Thrackle
namespace Ribbon
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {G : PlaneGraph V E} {R : Ribbon G F}

def ChartSystem (R : Ribbon G F) (T : Type*) := Σ f : T ↪ F, (t : T) → R.RegularChart (f t)

namespace ChartSystem
variable (P : R.ChartSystem T)

def label (d : Dart T) : F := (P.2 d.1).label d.2

theorem label_length (d : Dart T) : R.len (P.label d) = 8 :=
  (P.2 d.1).oct d.2

def run (d : Dart T) (i : Fin 2) : R.Side := (P.2 d.1).run d.2 i

def gap (d : Dart T) (i : Fin 2) : R.Side := (P.2 d.1).gap d.2 i

theorem opposite_run (d : Dart T) (i : Fin 2) : R.opposite (P.run d i) = P.label d :=
  (P.2 d.1).run_label _ _

theorem opposite_run_len (d : Dart T) (i : Fin 2) : R.len (R.opposite (P.run d i)) = 8 := by
  rw [P.opposite_run,P.label_length]

def runSlot (d : Dart T) (i : Fin 2) : Fin 8 := ⟨(R.other (P.run d i)).2.val,by
  have hL : R.len (R.other (P.run d i)).1 = 8 := P.opposite_run_len d i
  haveI : NeZero (R.len (R.other (P.run d i)).1) := ⟨by rw [hL]; decide⟩
  exact hL ▸ ZMod.val_lt (R.other (P.run d i)).2⟩

theorem runSystem_injective :
    Function.Injective (fun a : Dart T × Fin 2 => P.run a.1 a.2) := by
  rintro ⟨⟨t,k⟩,j⟩ ⟨⟨u,l⟩,h⟩ he
  have htu : t = u := P.1.injective (congrArg Sigma.fst he)
  subst u
  have hh := (P.2 t).run_injective (a₁ := (k,j)) (a₂ := (l,h)) he
  exact Prod.ext (Prod.ext rfl (congrArg (fun q : Fin 3 × Fin 2 => q.1) hh)) (congrArg (fun q : Fin 3 × Fin 2 => q.2) hh)

theorem labelled_runSlot_injective :
    Function.Injective (fun a : Dart T × Fin 2 => (P.label a.1,P.runSlot a.1 a.2)) := by
  intro a b he
  have hp : (R.other (P.run a.1 a.2)).1 = (R.other (P.run b.1 b.2)).1 := by
    change R.opposite (P.run a.1 a.2) = R.opposite (P.run b.1 b.2)
    rw [P.opposite_run,P.opposite_run]
    exact congrArg Prod.fst he
  have hq : (R.other (P.run a.1 a.2)).2.val = (R.other (P.run b.1 b.2)).2.val :=
    congrArg (fun x : F × Fin 8 => x.2.val) he
  apply P.runSystem_injective
  apply R.other_involution.injective
  generalize hA : R.other (P.run a.1 a.2) = s at hp hq ⊢
  generalize hB : R.other (P.run b.1 b.2) = t at hp hq ⊢
  rcases s with ⟨f,s⟩
  rcases t with ⟨g,t⟩
  change f = g at hp
  subst g
  have hPos : 0 < R.len f := R.positive f
  haveI : NeZero (R.len f) := ⟨hPos.ne'⟩
  exact congrArg (Sigma.mk f) (ZMod.val_injective _ hq)

theorem label_distinct (d : Dart T) : P.label d ≠ P.label (nextCorner d) := by
  rcases d with ⟨t,k⟩
  intro h
  have h' := (P.2 t).label.injective h
  change k = k+1 at h'
  exact (show ∀ k : Fin 3, k ≠ k+1 by decide) k h'

#print axioms labelled_runSlot_injective
#print axioms label_distinct
end ChartSystem
end Ribbon
end OSP.Thrackle
