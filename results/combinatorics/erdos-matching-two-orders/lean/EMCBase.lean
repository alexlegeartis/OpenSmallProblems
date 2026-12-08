import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset Function
open scoped BigOperators
namespace OSP.EMC

abbrev Edge := Finset ℕ
abbrev Family := Finset Edge

def UniformOn (n r : ℕ) (F : Family) : Prop :=
  ∀ e ∈ F, e ⊆ range n ∧ e.card = r

def Matching (M : Family) : Prop :=
  (M : Set Edge).PairwiseDisjoint id

def HasMatching (k : ℕ) (F : Family) : Prop :=
  ∃ M ⊆ F, Matching M ∧ k ≤ M.card

def Capped (s : ℕ) (F : Family) : Prop := ¬ HasMatching (s+1) F

def replace (i j : ℕ) (e : Edge) : Edge := insert i (e.erase j)

def Shifted (F : Family) : Prop :=
  ∀ ⦃i j e⦄, i < j → e ∈ F → j ∈ e → i ∉ e → replace i j e ∈ F

def Maximal (n r s : ℕ) (F : Family) : Prop :=
  ∀ e ∈ (range n).powersetCard r, e ∉ F → ¬ Capped s (insert e F)

def avoiding (v : ℕ) (F : Family) : Family := F.filter fun e => v∉e

def ONE (s : ℕ) (F : Family) : Prop := HasMatching s (avoiding 0 F)

end OSP.EMC
