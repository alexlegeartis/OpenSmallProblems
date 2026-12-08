import ThrackleRibbonLocal

namespace OSP.Thrackle
namespace Ribbon

variable {V E F : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : PlaneGraph V E} (R : Ribbon G F)

def IsOctagon (f : F) : Prop := R.len f = 8
def IsHexagon (f : F) : Prop := R.len f = 6
def IsDecagon (f : F) : Prop := R.len f = 10

def pairedEnds (s t : R.Side) : Prop :=
  ({R.edgeAt s,R.edgeAt (R.nextSide s)} : Finset E) =
    {R.edgeAt t,R.edgeAt (R.nextSide t)}

/-- Explicit cyclic arrangement in Song Lemma 4 (12 sides, o=6).
    Position 4k+0/1 is run k; 4k+2/3 is its outgoing gap. -/
structure RegularChart (f : F) where
  length : R.len f = 12
  start : ZMod (R.len f)
  label : Fin 3 ↪ F
  oct : ∀ k, R.IsOctagon (label k)
  run_label : ∀ k : Fin 3, ∀ j : Fin 2,
    R.opposite ⟨f,start + (4*k.val+j.val : ℕ)⟩ = label k
  gap_no_oct : ∀ k : Fin 3, ∀ j : Fin 2,
    ¬ R.IsOctagon (R.opposite ⟨f,start + (4*k.val+2+j.val : ℕ)⟩)

namespace RegularChart
variable {R} {f : F} (A : R.RegularChart f)

def run (k : Fin 3) (j : Fin 2) : R.Side :=
  ⟨f,A.start + (4*k.val+j.val : ℕ)⟩

def gap (k : Fin 3) (j : Fin 2) : R.Side :=
  ⟨f,A.start + (4*k.val+2+j.val : ℕ)⟩

theorem run_next (k : Fin 3) : R.nextSide (A.run k 0) = A.run k 1 := by
  unfold run Ribbon.nextSide
  apply congrArg (Sigma.mk f)
  change A.start + (↑(4*k.val+0) : ZMod (R.len f)) + 1 = A.start + (↑(4*k.val+1) : ZMod (R.len f))
  push_cast
  ring

theorem gap_next (k : Fin 3) : R.nextSide (A.gap k 0) = A.gap k 1 := by
  unfold gap Ribbon.nextSide
  apply congrArg (Sigma.mk f)
  change A.start + (↑(4*k.val+2+0) : ZMod (R.len f)) + 1 = A.start + (↑(4*k.val+2+1) : ZMod (R.len f))
  push_cast
  ring

theorem prev_gap_run (k : Fin 3) : R.prevSide (A.gap k 0) = A.run k 1 := by
  unfold gap run Ribbon.prevSide
  apply congrArg (Sigma.mk f)
  change A.start + (↑(4*k.val+2+0) : ZMod (R.len f)) - 1 =
         A.start + (↑(4*k.val+1) : ZMod (R.len f))
  push_cast
  ring

theorem next_gap_run (k : Fin 3) : R.nextSide (A.gap k 1) = A.run (k+1) 0 := by
  apply congrArg (Sigma.mk f)
  fin_cases k
  · change A.start + (3 : ZMod (R.len f)) + 1 = A.start + 4
    ring
  · change A.start + (7 : ZMod (R.len f)) + 1 = A.start + 8
    ring
  · have hc : ((2 : Fin 3)+1).val = 0 := by decide
    change A.start + (11 : ZMod (R.len f)) + 1 =
      A.start + (↑(4*((2 : Fin 3)+1).val+(0 : Fin 2).val) : ZMod (R.len f))
    rw [hc]
    simp only [Nat.mul_zero,zero_add,show (0 : Fin 2).val = 0 from rfl,Nat.cast_zero]
    change A.start + (11 : ZMod (R.len f)) + 1 = A.start + 0
    have hD : R.len f ∣ 12 := by rw [A.length]
    have hZ : (12 : ZMod (R.len f)) = 0 :=
      (ZMod.natCast_eq_zero_iff 12 (R.len f)).mpr hD
    linear_combination hZ

/-- The two explicit run sides of distinct labelled corners are distinct
    actual side incidences. (Physical edge injectivity is supplied separately
    by Song's simple boundary theorem.) -/
theorem run_injective :
    Function.Injective (fun a : Fin 3 × Fin 2 => A.run a.1 a.2) := by
  intro ⟨k,i⟩ ⟨l,j⟩ h
  have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  change A.start + ((4*k.val+i.val : ℕ) : ZMod (R.len f)) =
    A.start + ((4*l.val+j.val : ℕ) : ZMod (R.len f)) at he
  have hc := add_left_cancel he
  have hd (k : Fin 3) (i : Fin 2) : 4*k.val+i.val < R.len f := by
    rw [A.length]
    have := k.isLt; have := i.isLt; omega
  have ht := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (hd k i), ZMod.val_natCast_of_lt (hd l j)] at ht
  have hk : k.val = l.val := by have := i.isLt; have := j.isLt; omega
  have hi : i.val = j.val := by omega
  exact Prod.ext (Fin.ext hk) (Fin.ext hi)

theorem gap_injective :
    Function.Injective (fun a : Fin 3 × Fin 2 => A.gap a.1 a.2) := by
  intro ⟨k,i⟩ ⟨l,j⟩ h
  have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  change A.start + ((4*k.val+2+i.val : ℕ) : ZMod (R.len f)) =
    A.start + ((4*l.val+2+j.val : ℕ) : ZMod (R.len f)) at he
  have hc := add_left_cancel he
  have hd (k : Fin 3) (i : Fin 2) : 4*k.val+2+i.val < R.len f := by
    rw [A.length]
    have := k.isLt; have := i.isLt; omega
  have ht := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (hd k i), ZMod.val_natCast_of_lt (hd l j)] at ht
  have hk : k.val = l.val := by have := i.isLt; have := j.isLt; omega
  have hi : i.val = j.val := by omega
  exact Prod.ext (Fin.ext hk) (Fin.ext hi)

end RegularChart
end Ribbon
end OSP.Thrackle
