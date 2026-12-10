import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic

namespace OSP.MarcusBoxes

def grid : Nat := 128
def unit : Nat := 10000

def rt (t : Nat) : Nat :=
  let n := Nat.sqrt (t * unit^2 / grid)
  if grid * n^2 < t * unit^2 then n+1 else n

def hNum (m i : Nat) : Nat :=
  ((List.range (m+1)).map fun k => (i+1)^k * (grid-i-1)^(m-k)).sum

def upperNum (m i j : Nat) : Nat := (grid-j)^m * hNum m i
def upperDen (m : Nat) : Nat := grid^(2*m)
def pointDen : Int := (2 * grid * unit^2 : Nat)

def pointNum (i j : Nat) : Int :=
  let squareGap := unit^2 - (rt (grid-i) + rt (j+1))^2
  (Int.ofNat (2*i*squareGap)) - Int.ofNat ((j+1)*unit^2)

def inactive (m l i j : Nat) : Bool := decide (100 * upperNum m i j ≤ l * upperDen m)

def dominates (m l i j : Nat) : Bool :=
  let u := (upperNum m i j : Int)
  let d := (upperDen m : Int)
  let r := pointNum i j
  decide (500*u*pointDen ≤ (10*m*r + (4-(5 : Int)*m)*pointDen)*l*d)

def checkBox (m l i j : Nat) : Bool := inactive m l i j || dominates m l i j

def checkRow (m l k : Nat) : Bool :=
  (List.range 64).all fun j => checkBox m l (64+k) j

def baseCheck (m l : Nat) : Bool :=
  decide (l * m.factorial * 2^m * 2719^(2*m)
        < (2*m+1).factorial * 1000^(2*m) * 100)

theorem baseFive : baseCheck 5 47 = true := by decide
theorem baseSix : baseCheck 6 80 = true := by decide

theorem roundedSquareCheck (t : Fin 65) :
    grid * (rt t)^2 ≥ (t : Nat) * unit^2 := by
  revert t
  decide +kernel

theorem verifyFiveRows (i : Fin 64) : checkRow 5 47 i = true := by
  revert i
  decide +kernel

theorem verifySixRows (i : Fin 64) : checkRow 6 80 i = true := by
  revert i
  decide +kernel

theorem coverFive (i j : Nat) (hi₁ : 64 ≤ i) (hi₂ : i < 128) (hj : j < 64) :
    checkBox 5 47 i j = true := by
  let k : Fin 64 := ⟨i-64, by omega⟩
  have h := List.all_eq_true.mp (verifyFiveRows k) j (List.mem_range.mpr hj)
  have he : 64+(k : Nat) = i := by dsimp [k]; omega
  simpa [he] using h

theorem coverSix (i j : Nat) (hi₁ : 64 ≤ i) (hi₂ : i < 128) (hj : j < 64) :
    checkBox 6 80 i j = true := by
  let k : Fin 64 := ⟨i-64, by omega⟩
  have h := List.all_eq_true.mp (verifySixRows k) j (List.mem_range.mpr hj)
  have he : 64+(k : Nat) = i := by dsimp [k]; omega
  simpa [he] using h

def nontrivialCount (m l : Nat) : Nat :=
  ((List.range 64).map fun i =>
    (List.range 64).countP fun j => !inactive m l (64+i) j).sum

theorem countFive : nontrivialCount 5 47 = 237 := by decide +kernel
theorem countSix : nontrivialCount 6 80 = 19 := by decide +kernel

#print axioms coverFive
#print axioms coverSix
#print axioms countFive
#print axioms countSix

#print axioms baseFive
#print axioms roundedSquareCheck
#print axioms verifyFiveRows
#print axioms verifySixRows

end OSP.MarcusBoxes
