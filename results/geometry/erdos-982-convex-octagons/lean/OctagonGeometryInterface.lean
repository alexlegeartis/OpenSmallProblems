import Mathlib.Tactic
import OctagonBitRanks
import OctagonRanks

namespace OSP.Octagon

def edgeNumber (i j : Fin 8) : Fin 28 :=
  let a := min i.val j.val
  let b := max i.val j.val
  Fin.ofNat 28 (a*(15-a)/2 + b-a-1)

def len (D : Fin 28 → ℝ) (i j : Fin 8) : ℝ := D (edgeNumber i j)

def SmallPins (D : Fin 28 → ℝ) : Prop :=
  ∀ i a b c d : Fin 8, a≠i → b≠i → c≠i → d≠i →
   len D i a = len D i b ∨ len D i a = len D i c ∨ len D i a = len D i d ∨
   len D i b = len D i c ∨ len D i b = len D i d ∨ len D i c = len D i d

theorem pinReference {D : Fin 28 → ℝ} (h : SmallPins D)
    (i k a b c : Fin 8) (hk : k≠i) (ha : a≠i) (hb : b≠i) (hc : c≠i)
    (h1 : len D i a < len D i b) (h2 : len D i b < len D i c) :
    len D i k = len D i a ∨ len D i k = len D i b ∨ len D i k = len D i c := by
  simpa only [ne_of_lt h1, ne_of_lt h2, ne_of_lt (h1.trans h2), or_false] using h i k a b c hk ha hb hc

def CapTriples : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6), (6, 7, 0)]

def CapOrder (D : Fin 28 → ℝ) : Prop :=
  ∀ i j k : Fin 8, (i.val,j.val,k.val) ∈ CapTriples →
    len D i j < len D i k ∧ len D j k < len D i k

def QuadOrder (D : Fin 28 → ℝ) : Prop :=
  ∀ i j k l : Fin 8, i<j → j<k → k<l →
    len D i j + len D k l < len D i k + len D j l ∧
    len D i l + len D j k < len D i k + len D j l

def OneWitnessEachSide (D : Fin 28 → ℝ) : Prop :=
  ∀ j k a b : Fin 8, j<k → a≠j → a≠k → b≠j → b≠k → a≠b →
    ((j<a ∧ a<k) ↔ (j<b ∧ b<k)) →
    ¬(len D a j = len D a k ∧ len D b j = len D b k)

set_option maxHeartbeats 0 in
theorem capsForceFourDistances (D : Fin 28 → ℝ)
    (cap : CapOrder D) (quad : QuadOrder D) (witness : OneWitnessEachSide D) :
    ¬ SmallPins D := by
  intro small
  have href01 : len D 0 1 < len D 0 2 := (cap 0 1 2 (by decide)).1
  have href02 : len D 0 2 < len D 0 3 := (cap 0 2 3 (by decide)).1
  have href31 : len D 3 2 < len D 3 1 := (cap 1 2 3 (by decide)).2
  have href32 : len D 3 1 < len D 3 0 := (cap 0 1 3 (by decide)).2
  have href61 : len D 6 5 < len D 6 4 := (cap 4 5 6 (by decide)).2
  have href62 : len D 6 4 < len D 6 3 := (cap 3 4 6 (by decide)).2
  refine noOctagonRanks (bitRank D 0) (bitRank D 1) (bitRank D 2) (bitRank D 3) (bitRank D 4) (bitRank D 5) (bitRank D 6) (bitRank D 7) (bitRank D 8) (bitRank D 9) (bitRank D 10) (bitRank D 11) (bitRank D 12) (bitRank D 13) (bitRank D 14) (bitRank D 15) (bitRank D 16) (bitRank D 17) (bitRank D 18) (bitRank D 19) (bitRank D 20) (bitRank D 21) (bitRank D 22) (bitRank D 23) (bitRank D 24) (bitRank D 25) (bitRank D 26) (bitRank D 27)  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · simp only [bitRank_lt_iff]
    change len D 0 1 < len D 0 2
    exact (cap 0 1 2 (by decide)).1
  · simp only [bitRank_lt_iff]
    change len D 0 1 < len D 0 3
    exact (cap 0 1 3 (by decide)).1
  · simp only [bitRank_lt_iff]
    change len D 1 3 < len D 0 3
    exact (cap 0 1 3 (by decide)).2
  · simp only [bitRank_lt_iff]
    change len D 0 2 < len D 0 3
    exact (cap 0 2 3 (by decide)).1
  · simp only [bitRank_lt_iff]
    change len D 2 3 < len D 0 3
    exact (cap 0 2 3 (by decide)).2
  · simp only [bitRank_lt_iff]
    change len D 4 6 < len D 3 6
    exact (cap 3 4 6 (by decide)).2
  · simp only [bitRank_lt_iff]
    change len D 5 6 < len D 3 6
    exact (cap 3 5 6 (by decide)).2
  · simp only [bitRank_lt_iff]
    change len D 5 6 < len D 4 6
    exact (cap 4 5 6 (by decide)).2
  · simp only [bitRank_lt_iff]
    change len D 7 0 < len D 6 0
    exact (cap 6 7 0 (by decide)).2
  · simp only [bitRank_eq_iff]
    change len D 0 4 = len D 0 1 ∨ len D 0 4 = len D 0 2 ∨ len D 0 4 = len D 0 3
    exact pinReference small 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide) href01 href02
  · simp only [bitRank_eq_iff]
    change len D 0 5 = len D 0 1 ∨ len D 0 5 = len D 0 2 ∨ len D 0 5 = len D 0 3
    exact pinReference small 0 5 1 2 3 (by decide) (by decide) (by decide) (by decide) href01 href02
  · simp only [bitRank_eq_iff]
    change len D 0 6 = len D 0 1 ∨ len D 0 6 = len D 0 2 ∨ len D 0 6 = len D 0 3
    exact pinReference small 0 6 1 2 3 (by decide) (by decide) (by decide) (by decide) href01 href02
  · simp only [bitRank_eq_iff]
    change len D 0 7 = len D 0 1 ∨ len D 0 7 = len D 0 2 ∨ len D 0 7 = len D 0 3
    exact pinReference small 0 7 1 2 3 (by decide) (by decide) (by decide) (by decide) href01 href02
  · simp only [bitRank_eq_iff]
    change len D 3 6 = len D 3 2 ∨ len D 3 6 = len D 3 1 ∨ len D 3 6 = len D 3 0
    exact pinReference small 3 6 2 1 0 (by decide) (by decide) (by decide) (by decide) href31 href32
  · simp only [bitRank_eq_iff]
    change len D 6 0 = len D 6 5 ∨ len D 6 0 = len D 6 4 ∨ len D 6 0 = len D 6 3
    exact pinReference small 6 0 5 4 3 (by decide) (by decide) (by decide) (by decide) href61 href62
  · simp only [bitRank_eq_iff]
    change len D 6 1 = len D 6 5 ∨ len D 6 1 = len D 6 4 ∨ len D 6 1 = len D 6 3
    exact pinReference small 6 1 5 4 3 (by decide) (by decide) (by decide) (by decide) href61 href62
  · simp only [bitRank_eq_iff]
    change len D 6 2 = len D 6 5 ∨ len D 6 2 = len D 6 4 ∨ len D 6 2 = len D 6 3
    exact pinReference small 6 2 5 4 3 (by decide) (by decide) (by decide) (by decide) href61 href62
  · simp only [bitRank_eq_iff]
    change len D 1 2 = len D 1 3 ∨ len D 1 2 = len D 1 4 ∨ len D 1 2 = len D 1 5 ∨ len D 1 3 = len D 1 4 ∨ len D 1 3 = len D 1 5 ∨ len D 1 4 = len D 1 5
    exact small 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 1 2 = len D 1 3 ∨ len D 1 2 = len D 1 4 ∨ len D 1 2 = len D 1 6 ∨ len D 1 3 = len D 1 4 ∨ len D 1 3 = len D 1 6 ∨ len D 1 4 = len D 1 6
    exact small 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 1 2 = len D 1 3 ∨ len D 1 2 = len D 1 5 ∨ len D 1 2 = len D 1 6 ∨ len D 1 3 = len D 1 5 ∨ len D 1 3 = len D 1 6 ∨ len D 1 5 = len D 1 6
    exact small 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 1 2 = len D 1 4 ∨ len D 1 2 = len D 1 5 ∨ len D 1 2 = len D 1 6 ∨ len D 1 4 = len D 1 5 ∨ len D 1 4 = len D 1 6 ∨ len D 1 5 = len D 1 6
    exact small 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 0 = len D 7 2 ∨ len D 7 0 = len D 7 3 ∨ len D 7 0 = len D 7 4 ∨ len D 7 2 = len D 7 3 ∨ len D 7 2 = len D 7 4 ∨ len D 7 3 = len D 7 4
    exact small 7 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 0 = len D 7 3 ∨ len D 7 0 = len D 7 4 ∨ len D 7 0 = len D 7 5 ∨ len D 7 3 = len D 7 4 ∨ len D 7 3 = len D 7 5 ∨ len D 7 4 = len D 7 5
    exact small 7 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 1 = len D 7 2 ∨ len D 7 1 = len D 7 3 ∨ len D 7 1 = len D 7 4 ∨ len D 7 2 = len D 7 3 ∨ len D 7 2 = len D 7 4 ∨ len D 7 3 = len D 7 4
    exact small 7 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 1 = len D 7 2 ∨ len D 7 1 = len D 7 3 ∨ len D 7 1 = len D 7 5 ∨ len D 7 2 = len D 7 3 ∨ len D 7 2 = len D 7 5 ∨ len D 7 3 = len D 7 5
    exact small 7 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 1 = len D 7 3 ∨ len D 7 1 = len D 7 4 ∨ len D 7 1 = len D 7 5 ∨ len D 7 3 = len D 7 4 ∨ len D 7 3 = len D 7 5 ∨ len D 7 4 = len D 7 5
    exact small 7 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 2 = len D 7 3 ∨ len D 7 2 = len D 7 4 ∨ len D 7 2 = len D 7 5 ∨ len D 7 3 = len D 7 4 ∨ len D 7 3 = len D 7 5 ∨ len D 7 4 = len D 7 5
    exact small 7 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 2 = len D 7 3 ∨ len D 7 2 = len D 7 4 ∨ len D 7 2 = len D 7 6 ∨ len D 7 3 = len D 7 4 ∨ len D 7 3 = len D 7 6 ∨ len D 7 4 = len D 7 6
    exact small 7 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 2 = len D 7 3 ∨ len D 7 2 = len D 7 5 ∨ len D 7 2 = len D 7 6 ∨ len D 7 3 = len D 7 5 ∨ len D 7 3 = len D 7 6 ∨ len D 7 5 = len D 7 6
    exact small 7 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change len D 7 3 = len D 7 4 ∨ len D 7 3 = len D 7 5 ∨ len D 7 3 = len D 7 6 ∨ len D 7 4 = len D 7 5 ∨ len D 7 4 = len D 7 6 ∨ len D 7 5 = len D 7 6
    exact small 7 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 6 0 = len D 6 5 ∧ len D 7 0 = len D 7 5)
    exact witness 0 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 6 1 = len D 6 3 ∧ len D 7 1 = len D 7 3)
    exact witness 1 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 1 = len D 0 4 ∧ len D 6 1 = len D 6 4)
    exact witness 1 4 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 1 = len D 0 4 ∧ len D 7 1 = len D 7 4)
    exact witness 1 4 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 6 1 = len D 6 4 ∧ len D 7 1 = len D 7 4)
    exact witness 1 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 1 = len D 0 5 ∧ len D 6 1 = len D 6 5)
    exact witness 1 5 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 1 = len D 0 5 ∧ len D 7 1 = len D 7 5)
    exact witness 1 5 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 1 2 = len D 1 3 ∧ len D 6 2 = len D 6 3)
    exact witness 2 3 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 6 2 = len D 6 3 ∧ len D 7 2 = len D 7 3)
    exact witness 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 4 ∧ len D 1 2 = len D 1 4)
    exact witness 2 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 4 ∧ len D 6 2 = len D 6 4)
    exact witness 2 4 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 4 ∧ len D 7 2 = len D 7 4)
    exact witness 2 4 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 1 2 = len D 1 4 ∧ len D 6 2 = len D 6 4)
    exact witness 2 4 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 1 2 = len D 1 4 ∧ len D 7 2 = len D 7 4)
    exact witness 2 4 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 6 2 = len D 6 4 ∧ len D 7 2 = len D 7 4)
    exact witness 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 5 ∧ len D 1 2 = len D 1 5)
    exact witness 2 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 5 ∧ len D 6 2 = len D 6 5)
    exact witness 2 5 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 5 ∧ len D 7 2 = len D 7 5)
    exact witness 2 5 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 6 2 = len D 6 5 ∧ len D 7 2 = len D 7 5)
    exact witness 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 2 = len D 0 6 ∧ len D 7 2 = len D 7 6)
    exact witness 2 6 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 3 = len D 0 4 ∧ len D 1 3 = len D 1 4)
    exact witness 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 3 = len D 0 4 ∧ len D 7 3 = len D 7 4)
    exact witness 3 4 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 3 = len D 0 5 ∧ len D 1 3 = len D 1 5)
    exact witness 3 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 3 = len D 0 5 ∧ len D 7 3 = len D 7 5)
    exact witness 3 5 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 3 = len D 0 6 ∧ len D 1 3 = len D 1 6)
    exact witness 3 6 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 0 3 = len D 0 6 ∧ len D 7 3 = len D 7 6)
    exact witness 3 6 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff]
    change ¬(len D 1 4 = len D 1 5 ∧ len D 7 4 = len D 7 5)
    exact witness 4 5 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 3 = len D 1 2 → len D 0 3 < len D 0 2
    have hq := (quad 0 1 2 3 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 4 = len D 1 2 → len D 0 4 < len D 0 2
    have hq := (quad 0 1 2 4 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 5 = len D 1 2 → len D 0 5 < len D 0 2
    have hq := (quad 0 1 2 5 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 6 = len D 1 2 → len D 0 6 < len D 0 2
    have hq := (quad 0 1 2 6 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 5 = len D 1 4 → len D 0 5 < len D 0 4
    have hq := (quad 0 1 4 5 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 0 4 = len D 0 1 → len D 4 6 < len D 1 6
    have hq := (quad 0 1 4 6 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 6 = len D 1 4 → len D 0 6 < len D 0 4
    have hq := (quad 0 1 4 6 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 6 = len D 1 5 → len D 0 6 < len D 0 5
    have hq := (quad 0 1 5 6 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_le_iff]
    change ¬(len D 0 4 ≤ len D 0 2 ∧ len D 2 6 ≤ len D 4 6)
    have hq := (quad 0 2 4 6 (by decide) (by decide) (by decide)).1
    rintro ⟨hp,hq2⟩
    linarith only [hq,hp,hq2]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 0 4 = len D 0 2 → len D 4 6 < len D 2 6
    have hq := (quad 0 2 4 6 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 6 = len D 4 6 → len D 0 2 < len D 0 4
    have hq := (quad 0 2 4 6 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 7 = len D 4 7 → len D 0 2 < len D 0 4
    have hq := (quad 0 2 4 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 6 = len D 5 6 → len D 0 2 < len D 0 5
    have hq := (quad 0 2 5 6 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 7 = len D 5 7 → len D 0 2 < len D 0 5
    have hq := (quad 0 2 5 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 7 = len D 6 7 → len D 0 2 < len D 0 6
    have hq := (quad 0 2 6 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 7 = len D 0 7 → len D 2 6 < len D 0 6
    have hq := (quad 0 2 6 7 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_le_iff]
    change ¬(len D 0 4 ≤ len D 4 6 ∧ len D 3 6 ≤ len D 0 3)
    have hq := (quad 0 3 4 6 (by decide) (by decide) (by decide)).1
    rintro ⟨hp,hq2⟩
    linarith only [hq,hp,hq2]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 3 7 = len D 4 7 → len D 0 3 < len D 0 4
    have hq := (quad 0 3 4 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 3 7 = len D 5 7 → len D 0 3 < len D 0 5
    have hq := (quad 0 3 5 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 3 7 = len D 6 7 → len D 0 3 < len D 0 6
    have hq := (quad 0 3 6 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 3 7 = len D 0 7 → len D 3 6 < len D 0 6
    have hq := (quad 0 3 6 7 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 4 7 = len D 5 7 → len D 0 4 < len D 0 5
    have hq := (quad 0 4 5 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 4 7 = len D 6 7 → len D 0 4 < len D 0 6
    have hq := (quad 0 4 6 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 4 7 = len D 0 7 → len D 4 6 < len D 0 6
    have hq := (quad 0 4 6 7 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 5 7 = len D 6 7 → len D 0 5 < len D 0 6
    have hq := (quad 0 5 6 7 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 1 4 = len D 1 2 → len D 4 6 < len D 2 6
    have hq := (quad 1 2 4 6 (by decide) (by decide) (by decide)).1
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 2 7 = len D 1 7 → len D 2 6 < len D 1 6
    have hq := (quad 1 2 6 7 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 3 7 = len D 1 7 → len D 3 6 < len D 1 6
    have hq := (quad 1 3 6 7 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
  · simp only [bitRank_eq_iff, bitRank_lt_iff]
    change len D 3 7 = len D 2 7 → len D 3 6 < len D 2 6
    have hq := (quad 2 3 6 7 (by decide) (by decide) (by decide)).2
    intro he
    linarith only [hq,he]
#print axioms capsForceFourDistances
end OSP.Octagon
