import BorsukEightCoarseVertex

open scoped BigOperators

namespace BorsukEightCoarseCheck
open BorsukSevenWidthSimplex (centeredEnergy)

private theorem pLo_lt_max : ∀ j : Fin 7, pLo j < ellMax := by decide +kernel

theorem high_centered_gap {q p q₂ l u : ℝ} {d e : Fin 7 → ℝ}
    (hq₀ : 171/2000 ≤ q) (hq₁ : q ≤ 1/8)
    (hp₀ : 1/8 ≤ p) (hl : l ≤ 1081/8000) (hp : p ≤ l)
    (hq₂₀ : q ≤ q₂) (hq₂₁ : 1-q-6*p ≤ q₂) (hq₂₂ : q₂ ≤ l)
    (hpq : (1-q)/7 ≤ p) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 557/10000)
    (hd₀ : ∀ i, 0 ≤ d i) (he₀ : ∀ i, 0 ≤ e i)
    (hd : ∑ i, d i ≤ (708/1000)*(l-p)/q)
    (he : ∑ i, e i ≤ (1-p)/q*u+(708/1000)*(l-p)/q) :
    2*centeredEnergy (Fin.cases 0 (fun j => -u-d j+e j) : Fin 8 → ℝ) <
      1 - Real.sqrt ((l/q-1)*(l/q₂-1)) := by
  have hq : 0 < q := by linarith
  have hq₂ : 0 < q₂ := hq.trans_le hq₂₀
  have hlq : 0 ≤ l/q-1 := sub_nonneg.mpr ((le_div_iff₀ hq).2 (by linarith))
  have hlq₂ : 0 ≤ l/q₂-1 := sub_nonneg.mpr ((le_div_iff₀ hq₂).2 (by linarith))
  have hp₁ : p ≤ 1 := by linarith
  obtain ⟨i,hqL,hqH⟩ := BorsukEightCoarseGrid.q_cover hq₀ hq₁
  obtain ⟨j,hpL,hpH⟩ := BorsukEightCoarseGrid.p_cover hp₀ (hp.trans hl)
  have hl' : l ≤ (ellMax : ℝ) := by simpa [ellMax] using hl
  obtain ⟨hh,ha,hv,hU⟩ := box_bounds i j hqL hqH hpL hpH hl' hp hp₁ hq₂₀ hq₂₁ hq₂₂ hpq
  have hU₀ : 0 ≤ uMax i j := by
    exact_mod_cast ((mul_nonneg hlq hlq₂).trans hU)
  have hv₀ : 0 < (vMax i j : ℝ) := by
    have hpa : (pLo j : ℝ) < (ellMax : ℝ) := by exact_mod_cast pLo_lt_max j
    unfold vMax qLo
    push_cast
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hpa)) (by positivity)
  have ha₀ : 0 ≤ (aMax i j : ℝ) :=
    (div_nonneg (sub_nonneg.mpr hp₁) hq.le).trans ha
  obtain ⟨hb₀,hb₁⟩ := endpoints_from_box (box_certificate i j) hh
  have hV := all_vertices hb₀ hb₁ hU₀ hu₀ hu₁
  have hs₀ : 0 < (aMax i j : ℝ)*u+(vMax i j : ℝ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha₀ hu₀) hv₀
  have he' : ∑ i,e i ≤ (aMax i j : ℝ)*u+(vMax i j : ℝ) :=
    he.trans (add_le_add (mul_le_mul_of_nonneg_right ha hu₀) hv)
  exact (BorsukEightWidthAssembly.centered_width hv₀ hs₀ hd₀ he₀ (hd.trans hv) he' hV).trans_le
    (sub_le_sub_left (Real.sqrt_le_sqrt hU) 1)

#print axioms high_centered_gap
end BorsukEightCoarseCheck
