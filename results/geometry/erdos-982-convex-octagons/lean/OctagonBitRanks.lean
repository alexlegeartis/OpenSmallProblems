import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Std.Tactic.BVDecide
namespace OSP.Octagon

def orderRank {A : Type} [LinearOrder A] (d : Fin 28 → A) (i : Fin 28) : ℕ :=
  (Finset.univ.filter fun j => d j < d i).card

theorem orderRank_lt {A : Type} [LinearOrder A] (d : Fin 28 → A) {i j : Fin 28}
    (h : d i < d j) : orderRank d i < orderRank d j := by
  apply Finset.card_lt_card
  apply lt_of_le_not_ge
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, ((Finset.mem_filter.mp hk).2).trans h⟩
  · intro hji
    have hi : i ∈ Finset.univ.filter (fun k => d k < d j) := by simp [h]
    exact (lt_irrefl (d i)) (Finset.mem_filter.mp (hji hi)).2

theorem orderRank_eq {A : Type} [LinearOrder A] (d : Fin 28 → A) {i j : Fin 28}
    (h : d i = d j) : orderRank d i = orderRank d j := by
  simp [orderRank,h]

theorem orderRank_small {A : Type} [LinearOrder A] (d : Fin 28 → A) (i : Fin 28) :
    orderRank d i < 32 := by
  have hc := Finset.card_filter_le (s := (Finset.univ : Finset (Fin 28))) (p := fun j => d j < d i)
  simp at hc
  exact lt_of_le_of_lt hc (by decide)

def bitRank {A : Type} [LinearOrder A] (d : Fin 28 → A) (i : Fin 28) : BitVec 5 :=
  BitVec.ofNat 5 (orderRank d i)

theorem bitRank_toNat {A : Type} [LinearOrder A] (d : Fin 28 → A) (i : Fin 28) :
    (bitRank d i).toNat = orderRank d i := by
  simp [bitRank,Nat.mod_eq_of_lt (orderRank_small d i)]

theorem bitRank_lt_iff {A : Type} [LinearOrder A] (d : Fin 28 → A) (i j : Fin 28) :
    bitRank d i < bitRank d j ↔ d i < d j := by
  change (bitRank d i).toNat < (bitRank d j).toNat ↔ _
  rw [bitRank_toNat,bitRank_toNat]
  constructor
  · intro h
    rcases lt_trichotomy (d i) (d j) with hlt | he | hgt
    · exact hlt
    · rw [orderRank_eq d he] at h
      exact (Nat.lt_irrefl _ h).elim
    · exact (Nat.lt_asymm (orderRank_lt d hgt) h).elim
  · exact orderRank_lt d

theorem bitRank_eq_iff {A : Type} [LinearOrder A] (d : Fin 28 → A) (i j : Fin 28) :
    bitRank d i = bitRank d j ↔ d i = d j := by
  constructor
  · intro h
    rcases lt_trichotomy (d i) (d j) with hlt | he | hgt
    · have hb := (bitRank_lt_iff d i j).2 hlt
      change (bitRank d i).toNat < (bitRank d j).toNat at hb
      rw [h] at hb
      exact (Nat.lt_irrefl _ hb).elim
    · exact he
    · have hb := (bitRank_lt_iff d j i).2 hgt
      change (bitRank d j).toNat < (bitRank d i).toNat at hb
      rw [h] at hb
      exact (Nat.lt_irrefl _ hb).elim
  · intro h
    exact congrArg (BitVec.ofNat 5) (orderRank_eq d h)

theorem bitRank_le_iff {A : Type} [LinearOrder A] (d : Fin 28 → A) (i j : Fin 28) :
    bitRank d i ≤ bitRank d j ↔ d i ≤ d j := by
  change (bitRank d i).toNat ≤ (bitRank d j).toNat ↔ _
  have hb := bitRank_lt_iff d j i
  change (bitRank d j).toNat < (bitRank d i).toNat ↔ d j < d i at hb
  simpa only [not_lt] using not_congr hb

#print axioms bitRank_lt_iff
#print axioms bitRank_eq_iff
#print axioms bitRank_le_iff
end OSP.Octagon
