import BorsukSevenWidthSimplex
import BorsukEightSimplexWeights

open scoped BigOperators

namespace BorsukEightWidthPatterns
noncomputable section


open BorsukSevenWidthSimplex (centeredEnergy)

def point (i j : Fin 8) (S V u : ℝ) : Fin 8 → ℝ :=
  Fin.cases 0 (fun k => -u + (if i.val = k.val + 1 then S else 0) -
    (if j.val = k.val + 1 then V else 0))

def first (i : Fin 8) (S : ℝ) : ℝ :=
  if i.val = 0 then 0 else S
def negFirst (i j : Fin 8) (V : ℝ) : ℝ :=
  if j.val = 0 then 0 else if i.val = 0 ∨ i.val = j.val then V else 0
def negSecond (i j : Fin 8) (V : ℝ) : ℝ :=
  if j.val = 0 ∨ i.val = 0 ∨ i.val = j.val then 0 else V

def energy (x y t : ℝ) : ℝ :=
  2 * (x^2 + y^2 + 5*t^2 - (x+y+5*t)^2/8)

set_option maxHeartbeats 2000000 in
lemma vertex_energy (i j : Fin 8) (S V u : ℝ) :
    2 * centeredEnergy (point i j S V u) =
      energy (-u + first i S - negFirst i j V) (-u - negSecond i j V) (-u) := by
  fin_cases i <;> fin_cases j <;>
    simp only [centeredEnergy, Fin.sum_univ_succ, Fin.sum_univ_zero, point,
      Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, Fin.val_mk,
      first, negFirst, negSecond, Fintype.card_fin, energy] <;> norm_num <;> ring

#print axioms vertex_energy
end
end BorsukEightWidthPatterns
