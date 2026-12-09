import Mathlib.Tactic

namespace BorsukEightCoarseCheck

def qLo (i : Nat) : ℚ := (855 + 16*(i : ℚ))/10000
def qHi (i : Nat) : ℚ := min (qLo (i+1)) (1/8)
def pLo (j : Nat) : ℚ := (1250 + 16*(j : ℚ))/10000
def pHi (j : Nat) : ℚ := min (pLo (j+1)) (1081/8000)
def ellMax : ℚ := 1081/8000

def qTwo (i j : Nat) : ℚ := max (qLo i) (1 - qHi i - 6*pHi j)
def aMax (i j : Nat) : ℚ := (1 - pLo j)/qLo i
def vMax (i j : Nat) : ℚ := (708/1000)*(ellMax-pLo j)/qLo i
def uMax (i j : Nat) : ℚ := (ellMax/qLo i-1)*(ellMax/qTwo i j-1)

def energy (x y t : ℚ) : ℚ :=
  2*(x*x+y*y+5*t*t - (x+y+5*t)*(x+y+5*t)/8)

def differences (S V : ℚ) : List (ℚ × ℚ) :=
  [(0,0),(S,0),(-V,0),(S-V,0),(S,-V)]

def usable (i j : Nat) : Bool :=
  decide ((1-qHi i)/7 ≤ pHi j ∧ qTwo i j ≤ ellMax)

def endpointOK (A V U u : ℚ) : Bool :=
  let S := A*u+V
  (differences S V).all (fun d =>
    let tau := 1 - energy (-u+d.1) (-u+d.2) (-u)
    decide (0 < tau ∧ U < tau*tau))

def boxOK (i j : Nat) : Bool :=
  !usable i j || (endpointOK (aMax i j) (vMax i j) (uMax i j) 0 &&
    endpointOK (aMax i j) (vMax i j) (uMax i j) (557/10000))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem box_certificate : ∀ (i : Fin 25) (j : Fin 7), boxOK i.val j.val = true := by
  decide +kernel

#print axioms box_certificate
end BorsukEightCoarseCheck
