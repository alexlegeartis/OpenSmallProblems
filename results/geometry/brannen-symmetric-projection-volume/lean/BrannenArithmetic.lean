import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace OSP.Brannen

def slice (m : ℕ) (v : ℚ) : ℚ :=
  (∑ j ∈ Finset.range (m+1),
    (-1 : ℚ)^j * (m.choose j : ℚ) * (max 0 ((m:ℚ)+v-2*j))^m) / (m.factorial : ℚ)

def coreVol (n : ℕ) : ℚ := slice n 1 - slice n (-1)

def coreFacet (n : ℕ) : ℚ := slice (n-1) 0 - slice (n-1) (-2)

def coreRatio (n : ℕ) : ℚ :=
  ((n:ℚ)+1)*(2*coreFacet n)^n/(coreVol n)^(n-1)

theorem core_data5 : coreVol 5 = 88/5 ∧ coreFacet 5 = 22/3 ∧ coreRatio 5 = 6875/162 := by
  norm_num [coreRatio,coreVol,coreFacet,slice,Finset.sum_range_succ,Nat.choose_succ_succ,
    max_def,Nat.factorial_succ]

theorem core_data10 : coreVol 10 = 381773117/907200 ∧ coreFacet 10 = 34706647/181440 ∧
    coreRatio 10 = 216916543750000/121541485527 := by
  norm_num [coreRatio,coreVol,coreFacet,slice,Finset.sum_range_succ,Nat.choose_succ_succ,
    max_def,Nat.factorial_succ]

theorem exact_core_comparison : coreRatio 5^2 / coreRatio 10 = 181561972207/179919258048 ∧
    coreRatio 10 < coreRatio 5^2 := by
  rw [core_data5.2.2,core_data10.2.2]
  norm_num

#print axioms exact_core_comparison
end OSP.Brannen
