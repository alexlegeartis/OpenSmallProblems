import BorsukSixHalfCore
open scoped BigOperators
namespace OSP.Borsuk

theorem lower_half_corner {q : ℝ} (hq : 1 ≤ q) {x : Fin 5 → ℝ}
    (h : LowerHalf q x) : CornerValid x := by
  refine ⟨h.1,fun i => ?_⟩
  have hn := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 1+q by linarith only [hq]) (abs_nonneg (x i))
  exact hn.trans (h.2 i)

theorem lower_half_scaling {q : ℝ} {x : Fin 5 → ℝ} (h : LowerHalf q x)
    {a : ℝ} (ha : 0 ≤ a) : LowerHalf q (fun i => a*x i) := by
  refine ⟨?_,?_⟩
  · intro i j hij
    rw [← mul_add]
    exact mul_nonneg ha (h.1 i j hij)
  · intro i
    have hh := mul_le_mul_of_nonneg_left (h.2 i) ha
    rw [abs_mul,abs_of_nonneg ha,← Finset.mul_sum]
    nlinarith only [hh]

theorem energy_scaling_five {a : ℝ} (x : Fin 5 → ℝ) :
    energy (fun i => a*x i) = a^2*energy x := by
  simp only [energy,mul_pow,Finset.mul_sum]

theorem dot_scaling_five {a b : ℝ} (x y : Fin 5 → ℝ) :
    coordinatesDot (fun i => a*x i) (fun i => b*y i) = (a*b)*coordinatesDot x y := by
  unfold coordinatesDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem same_negative_pair {m : ℕ} {x y : Fin m → ℝ}
    (hx : CornerValid x) (hy : CornerValid y) {i : Fin m}
    (hxi : x i < 0) (hyi : y i < 0) : 0 ≤ coordinatesDot x y := by
  apply Finset.sum_nonneg
  intro k _
  by_cases he : k=i
  · subst k
    exact mul_nonneg_of_nonpos_of_nonpos hxi.le hyi.le
  · exact mul_nonneg (by linarith only [hxi,hx.1 k i he])
      (by linarith only [hyi,hy.1 k i he])

theorem lower_half_unit_bound {q : ℝ} (hq : 1 ≤ q) (hl : 3/2 ≤ 2/q) (hl' : 2/q ≤ 3)
    {x y : Fin 5 → ℝ} (hx : LowerHalf q x) (hy : LowerHalf q y) (ex : energy x=1) (ey : energy y=1) :
    -((2*(2/q)-3)/((2/q)^2+4)) ≤ coordinatesDot x y := by
  classical
  let C := (2*(2/q)-3)/((2/q)^2+4)
  change -C ≤ coordinatesDot x y
  have hC : 0 ≤ C := div_nonneg (by linarith only [hl]) (by positivity)
  have hc_x := lower_half_corner hq hx
  have hc_y := lower_half_corner hq hy
  by_cases hn_x : ∀ i, 0 ≤ x i
  · have hnon : 0 ≤ coordinatesDot x y := by
      by_cases hn_y : ∀ i, 0 ≤ y i
      · exact nonnegative_pair hn_x hn_y
      · push Not at hn_y
        obtain ⟨j,hj⟩ := hn_y
        simpa only [coordinatesDot,mul_comm] using one_negative_pair hc_y hc_x hj hn_x
    linarith only [hC,hnon]
  · push Not at hn_x
    obtain ⟨i,hxi⟩ := hn_x
    by_cases hn_y : ∀ i, 0 ≤ y i
    · linarith only [hC,one_negative_pair hc_x hc_y hxi hn_y]
    · push Not at hn_y
      obtain ⟨j,hyj⟩ := hn_y
      by_cases hij : i=j
      · subst j
        linarith only [hC,same_negative_pair hc_x hc_y hxi hyj]
      · let a := (-x i)⁻¹
        let b := (-y j)⁻¹
        have ha : 0 < a := inv_pos.mpr (neg_pos.mpr hxi)
        have hb : 0 < b := inv_pos.mpr (neg_pos.mpr hyj)
        have hax : a*x i = -1 := by
          dsimp [a]
          rw [inv_neg,neg_mul,inv_mul_cancel₀ hxi.ne]
        have hby : b*y j = -1 := by
          dsimp [b]
          rw [inv_neg,neg_mul,inv_mul_cancel₀ hyj.ne]
        have h := lower_half_pair_scaled hq hl hl' hij (lower_half_scaling hx ha.le)
          (lower_half_scaling hy hb.le) hax hby
        rw [energy_scaling_five,energy_scaling_five,ex,ey,mul_one,mul_one,
            Real.sqrt_sq ha.le,Real.sqrt_sq hb.le,dot_scaling_five] at h
        change -C*(a*b) ≤ (a*b)*coordinatesDot x y at h
        rw [mul_comm (-C)] at h
        exact le_of_mul_le_mul_left h (mul_pos ha hb)

theorem lower_half_analytic_constant {x y : Fin 5 → ℝ}
    (hx : LowerHalf (547/500) x) (hy : LowerHalf (547/500) y)
    (ex : energy x=1) (ey : energy y=1) :
    -(897/10000) ≤ coordinatesDot x y := by
  exact (by norm_num : -(897/10000:ℝ) ≤ -((2*(2/(547/500))-3)/((2/(547/500))^2+4))).trans
    (lower_half_unit_bound (by norm_num) (by norm_num) (by norm_num) hx hy ex ey)

#print axioms lower_half_unit_bound
#print axioms lower_half_analytic_constant
end OSP.Borsuk
