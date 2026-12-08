import KPPhysical
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

def epsR (nearest : Bool) : ℚ := if nearest then 1 else -1
def skewR (nearest : Bool) (k : Fin 2) : ℚ :=
  if 0 < epsR nearest * V k then 1/4 else 3/4
def addRR (nearest : Bool) (k : Fin 2) : ℚ :=
  (∑ i : Fin 9, gale i k * (∑ j : Fin 3, (p i j)^2)) + skewR nearest k * V k
def radSqR (nearest : Bool) (i : Fin 9) : ℚ :=
  1 + |addRR nearest 0| + |addRR nearest 1| +
    (if i = 4 then addRR nearest 0 else if i = 8 then addRR nearest 1 else 0)

theorem eps_cast (b : Bool) : (epsR b : ℝ) = eps b := by cases b <;> norm_num [epsR,eps]
theorem skew_cast (b : Bool) (k : Fin 2) : (skewR b k : ℝ) = skew b k := by
  have h : (0:ℝ) < eps b * (V k : ℝ) ↔ (0:ℚ) < epsR b * V k := by rw [← eps_cast]; exact_mod_cast Iff.rfl
  unfold skewR skew
  by_cases ha : (0:ℚ) < epsR b * V k
  · simp [ha,h.mpr ha]
  · have hr : ¬ ((0:ℝ) < eps b * (V k : ℝ)) := fun hh => ha (h.mp hh)
    simp [ha,hr]
theorem addR_cast (b : Bool) (k : Fin 2) : (addRR b k : ℝ) = addR b k := by
  unfold addRR addR M sumG normP
  push_cast
  rw [skew_cast]
theorem radius_cast (b : Bool) (i : Fin 9) : (radSqR b i : ℝ) = radSq b i := by
  unfold radSqR radSq
  split_ifs <;> push_cast <;> simp [addR_cast]

theorem rational_radius_pos (b : Bool) (i : Fin 9) : 0 < radSqR b i := by
  have h := radSq_pos b i
  rw [← radius_cast] at h
  exact_mod_cast h

theorem pair_strict : dist (tgt 1) (tgt 6) < dist (src 1) (src 6) :=
  lt_of_le_of_ne (metric_contraction 1 6) (by
    intro hh
    have he := (metric_tight_path 1 6 (by decide)).mp hh
    norm_num at he)

#print axioms radius_cast
#print axioms rational_radius_pos
#print axioms pair_strict
end
end OSP.KPWitness
