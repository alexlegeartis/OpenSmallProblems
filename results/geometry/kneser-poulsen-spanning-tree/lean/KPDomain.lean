import KPParam
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

def freeIndex : Fin 5 → Fin 9 := ![0,2,3,5,7]

theorem freeCoeffBounds (j : Fin 5) (k : Fin 2) :
    (1/10 : ℝ) ≤ (gale (freeIndex j) k : ℝ) ∧ (gale (freeIndex j) k : ℝ) ≤ 2 := by
  have h : ∀ (a : Fin 5) (b : Fin 2), (1/10 : ℚ) ≤ gale (freeIndex a) b ∧ gale (freeIndex a) b ≤ 2 := by
    decide +kernel
  constructor
  · have hh : (1:ℝ) ≤ 10 * (gale (freeIndex j) k : ℝ) := by
      exact_mod_cast (show (1:ℚ) ≤ 10 * gale (freeIndex j) k by linarith [(h j k).1])
    linarith
  · exact_mod_cast (h j k).2

theorem sumG_free (u : Fin 5 → ℝ) (k : Fin 2) :
    sumG (opaqueBits u) k = ∑ j : Fin 5, (gale (freeIndex j) k : ℝ) * u j := by
  simp only [sumG, Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (gale 0 k : ℝ) * u 0 + ((gale 1 k : ℝ) * 0 + ((gale 2 k : ℝ) * u 1 + ((gale 3 k : ℝ) * u 2 + ((gale 4 k : ℝ) * 0 + ((gale 5 k : ℝ) * u 3 + ((gale 6 k : ℝ) * 0 + ((gale 7 k : ℝ) * u 4 + ((gale 8 k : ℝ) * 0 + (0))))))))) =
    (gale 0 k : ℝ) * u 0 + ((gale 2 k : ℝ) * u 1 + ((gale 3 k : ℝ) * u 2 + ((gale 5 k : ℝ) * u 3 + ((gale 7 k : ℝ) * u 4 + (0)))))
  ring

theorem rhs_le (b : Bool) (t : ℝ) (ht : t ∈ Set.Icc (1/4:ℝ) (3/4)) (k : Fin 2) :
    coneRhs b t k ≤ 7 := by
  have ha : (V 0 : ℝ) < 4 := by exact_mod_cast (show V 0 < (4:ℚ) by linarith [checked_slopes.2.1])
  have hb : (-7 : ℝ) < (V 1 : ℝ) := by exact_mod_cast (show (-7:ℚ) < V 1 by linarith [checked_slopes.2.2.1])
  have hc : 0 ≤ t-1/4 := sub_nonneg.mpr ht.1
  have hd : 0 ≤ 3/4-t := sub_nonneg.mpr ht.2
  have h := rhs_forms b t
  fin_cases k
  · change coneRhs b t 0 ≤ _
    rw [h.1]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) hc] |
        nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) hd]
  · change coneRhs b t 1 ≤ _
    rw [h.2]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hc] |
        nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hd]

theorem rhs_lower_middle (b : Bool) (t : ℝ) (ht : t ∈ Set.Icc (3/8:ℝ) (5/8)) (k : Fin 2) :
    (3/8 : ℝ) ≤ coneRhs b t k := by
  have ha : (3 : ℝ) < (V 0 : ℝ) := by exact_mod_cast (show (3:ℚ) < V 0 by linarith [checked_slopes.1])
  have hb : (V 1 : ℝ) < (-6 : ℝ) := by exact_mod_cast (show V 1 < (-6:ℚ) by linarith [checked_slopes.2.2.2])
  have hc : 0 ≤ t-1/4 := by have := ht.1; linarith
  have hd : 0 ≤ 3/4-t := by have := ht.2; linarith
  have h := rhs_forms b t
  have hl := ht.1
  have hr := ht.2
  fin_cases k
  · change _ ≤ coneRhs b t 0
    rw [h.1]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) hc] |
        nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) hd]
  · change _ ≤ coneRhs b t 1
    rw [h.2]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hc] |
        nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hd]

theorem domain_in_box (b : Bool) (t : ℝ) (ht : t ∈ Set.Icc (1/4:ℝ) (3/4))
    {u : Fin 5 → ℝ} (hu : u ∈ Domain b t) : ∀ j, u j ∈ Set.Icc (0:ℝ) 70 := by
  intro j
  refine ⟨hu.1 j, ?_⟩
  have hj := hu.2 0
  rw [sumG_free] at hj
  have hnon (i : Fin 5) : 0 ≤ (gale (freeIndex i) 0 : ℝ) * u i :=
    mul_nonneg (by have := (freeCoeffBounds i 0).1; linarith) (hu.1 i)
  have hle := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hnon i)
    (Finset.mem_univ j)
  have hm := mul_le_mul_of_nonneg_right (freeCoeffBounds j 0).1 (hu.1 j)
  linarith [rhs_le b t ht 0]

theorem box_in_domain_middle (b : Bool) (t : ℝ) (ht : t ∈ Set.Icc (3/8:ℝ) (5/8))
    {u : Fin 5 → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) (1/100)) : u ∈ Domain b t := by
  refine ⟨fun j => (hu j).1, fun k => ?_⟩
  rw [sumG_free]
  have hh : ∑ j : Fin 5, (gale (freeIndex j) k : ℝ) * u j ≤ ∑ _ : Fin 5, (2:ℝ)*(1/100) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul (freeCoeffBounds j k).2 (hu j).2 (hu j).1 (by norm_num)
  have hx := rhs_lower_middle b t ht k
  norm_num at hh
  linarith

#print axioms domain_in_box
#print axioms box_in_domain_middle
end
end OSP.KPWitness
