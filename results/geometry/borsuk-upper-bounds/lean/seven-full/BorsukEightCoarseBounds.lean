import BorsukEightCoarseInterpret
import BorsukEightCoarseGrid

namespace BorsukEightCoarseCheck

theorem box_bounds {q p q₂ l : ℝ} (i : Fin 25) (j : Fin 7)
    (hqL : (qLo i : ℝ) ≤ q) (hqH : q ≤ (qHi i : ℝ))
    (hpL : (pLo j : ℝ) ≤ p) (hpH : p ≤ (pHi j : ℝ))
    (hl : l ≤ (ellMax : ℝ)) (hp : p ≤ l) (hp' : p ≤ 1)
    (hq₂₀ : q ≤ q₂) (hq₂₁ : 1-q-6*p ≤ q₂) (hq₂₂ : q₂ ≤ l)
    (hpq : (1-q)/7 ≤ p) :
    usable i j = true ∧
    (1-p)/q ≤ (aMax i j : ℝ) ∧
    (708/1000)*(l-p)/q ≤ (vMax i j : ℝ) ∧
    (l/q-1)*(l/q₂-1) ≤ (uMax i j : ℝ) := by
  have hql : 0 < (qLo i : ℝ) := by
    unfold qLo
    push_cast
    positivity
  have hq : 0 < q := lt_of_lt_of_le hql hqL
  have hqs : 0 < q₂ := lt_of_lt_of_le hq hq₂₀
  have hq2cast : (qTwo i j : ℝ) =
      max (qLo i : ℝ) (1-(qHi i : ℝ)-6*(pHi j : ℝ)) := by
    unfold qTwo
    push_cast
    rfl
  have hqL₂ : (qTwo i j : ℝ) ≤ q₂ := by
    rw [hq2cast]
    apply max_le (hqL.trans hq₂₀)
    linarith
  have hq2pos : 0 < (qTwo i j : ℝ) := by
    rw [hq2cast]
    exact hql.trans_le (le_max_left _ _)
  have huse : usable i j = true := by
    apply decide_eq_true
    constructor
    · exact_mod_cast (show (1-(qHi i : ℝ))/7 ≤ (pHi j : ℝ) by linarith)
    · exact_mod_cast (hqL₂.trans (hq₂₂.trans hl))
  refine ⟨huse, ?_, ?_, ?_⟩
  · unfold aMax
    push_cast
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hp') hql hqL).trans
      (div_le_div_of_nonneg_right (by linarith) hql.le)
  · unfold vMax
    push_cast
    have hn : 0 ≤ (708/1000:ℝ)*(l-p) := mul_nonneg (by norm_num) (sub_nonneg.mpr hp)
    exact (div_le_div_of_nonneg_left hn hql hqL).trans
      (div_le_div_of_nonneg_right (by linarith) hql.le)
  · unfold uMax
    push_cast
    have hl₀ : 0 ≤ l := hqs.le.trans hq₂₂
    have hlq : 0 ≤ l/q-1 := sub_nonneg.mpr ((le_div_iff₀ hq).2 (by linarith))
    have hlq₂ : 0 ≤ l/q₂-1 := sub_nonneg.mpr ((le_div_iff₀ hqs).2 (by linarith))
    have hp1 : l/q-1 ≤ (ellMax:ℝ)/(qLo i : ℝ)-1 :=
      sub_le_sub_right ((div_le_div_of_nonneg_left hl₀ hql hqL).trans
        (div_le_div_of_nonneg_right hl hql.le)) 1
    have hp2 : l/q₂-1 ≤ (ellMax:ℝ)/(qTwo i j : ℝ)-1 :=
      sub_le_sub_right ((div_le_div_of_nonneg_left hl₀ hq2pos hqL₂).trans
        (div_le_div_of_nonneg_right hl hq2pos.le)) 1
    exact mul_le_mul hp1 hp2 hlq₂ (hlq.trans hp1)

#print axioms box_bounds
end BorsukEightCoarseCheck
