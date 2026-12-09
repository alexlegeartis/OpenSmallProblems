import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace OSP.Green25
noncomputable def midpointDrop (x y : ℝ) : ℝ := (|x|+|y|)/2 - |(x+y)/2|
theorem midpointDrop_nonneg (x y : ℝ) : 0≤midpointDrop x y := by
  unfold midpointDrop
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le x y]
theorem midpointDrop_cross {x y d : ℝ} (hx : x≤ -d) (hy : d≤y) (hd : 0≤d) :
    d≤midpointDrop x y := by
  have hx0 : x≤0 := by linarith only [hx,hd]
  have hy0 : 0≤y := hd.trans hy
  unfold midpointDrop
  rw [abs_of_nonpos hx0,abs_of_nonneg hy0,abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  by_cases h : 0≤x+y
  · rw [abs_of_nonneg h]; linarith only [hx]
  · rw [abs_of_nonpos (le_of_not_ge h)]; linarith only [hy]
theorem midpointDrop_cross_either {x y d : ℝ} (hd : 0≤d)
    (h : (x≤ -d ∧ d≤y) ∨ (y≤ -d ∧ d≤x)) : d≤midpointDrop x y := by
  rcases h with h|h
  · exact midpointDrop_cross h.1 h.2 hd
  · simpa only [midpointDrop,add_comm y x,add_comm |y| |x|] using midpointDrop_cross h.1 h.2 hd
theorem block_midpoint_bound {ι : Type*} (I C : Finset ι)
    (hCI : C⊆I) (x y : ι→ℝ) {d : ℝ} (hd : 0≤d)
    (hcross : ∀ i∈C,(x i≤ -d ∧ d≤y i) ∨ (y i≤ -d ∧ d≤x i)) :
    (∑ i∈I, |(x i+y i)/2|) ≤ ((∑ i∈I,|x i|)+(∑ i∈I,|y i|))/2-C.card*d := by
  have hC : C.card*d≤∑ i∈C,midpointDrop (x i) (y i) := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum fun i hi => midpointDrop_cross_either hd (hcross i hi) :
        (∑ _i∈C,d)≤∑ i∈C,midpointDrop (x i) (y i))
  have htop := hC.trans (Finset.sum_le_sum_of_subset_of_nonneg hCI
    (fun i _ _ => midpointDrop_nonneg (x i) (y i)))
  unfold midpointDrop at htop
  rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_add_distrib] at htop
  linarith only [htop]
#print axioms block_midpoint_bound
end OSP.Green25
