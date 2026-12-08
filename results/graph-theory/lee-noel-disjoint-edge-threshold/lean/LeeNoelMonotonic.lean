import LeeNoelSmall
namespace OSP.LeeNoel
noncomputable section
open Set

theorem diff_scale_le {r c x : ℝ} (hr : 0 ≤ r) (hc : c ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Ico (0:ℝ) 1) : diff r (c*x) ≤ c*diff r x := by
  have hz0 (z : ℝ) (hz : z ∈ Icc 0 x) : z ∈ Ico (0:ℝ) 1 := ⟨hz.1,hz.2.trans_lt hx.2⟩
  have hz1 (z : ℝ) (hz : z ∈ Icc 0 x) : c*z ∈ Ico (0:ℝ) 1 := by
    refine ⟨mul_nonneg hc.1 hz.1, ?_⟩
    exact (mul_le_of_le_one_left hz.1 hc.2).trans_lt (hz0 z hz).2
  have toO {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.1],hz.2⟩
  refine compareFromZero (f := fun z => diff r (c*z)) (g := fun z => c*diff r z) (c := x) ⟨hx.1,le_rfl⟩ (by simp [diff_zero])
    (f' := fun z => r*avg (r+1) (c*z)*c) (g' := fun z => c*(r*avg (r+1) z)) ?_ ?_ ?_
  · intro z hz
    have h : HasDerivAt (fun v : ℝ => c*v) c z := by
      convert! (hasDerivAt_id z).const_mul c using 1 <;> simp
    exact (hasDerivAt_diff r (toO (hz1 z hz))).comp z h
  · intro z hz
    exact (hasDerivAt_diff r (toO (hz0 z hz))).const_mul c
  · intro z hz
    rw [mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (avg_mono_x (by linarith) (hz1 z hz) (hz0 z hz) (mul_le_of_le_one_left hz.1 hc.2)) hr) hc.1

theorem avg_scale_le {r c x : ℝ} (hr : 0 ≤ r) (hc : c ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Ico (0:ℝ) 1) : avg r (c*x) ≤ 1+c^2*(avg r x-1) := by
  have hz0 (z : ℝ) (hz : z ∈ Icc 0 x) : z ∈ Ico (0:ℝ) 1 := ⟨hz.1,hz.2.trans_lt hx.2⟩
  have hz1 (z : ℝ) (hz : z ∈ Icc 0 x) : c*z ∈ Ico (0:ℝ) 1 := by
    refine ⟨mul_nonneg hc.1 hz.1, ?_⟩
    exact (mul_le_of_le_one_left hz.1 hc.2).trans_lt (hz0 z hz).2
  have toO {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.1],hz.2⟩
  refine compareFromZero (f := fun z => avg r (c*z)) (g := fun z => 1+c^2*(avg r z-1)) (c := x) ⟨hx.1,le_rfl⟩ (by simp [avg_zero])
    (f' := fun z => r*diff (r+1) (c*z)*c) (g' := fun z => c^2*(r*diff (r+1) z)) ?_ ?_ ?_
  · intro z hz
    have h : HasDerivAt (fun v : ℝ => c*v) c z := by
      convert! (hasDerivAt_id z).const_mul c using 1 <;> simp
    exact (hasDerivAt_avg r (toO (hz1 z hz))).comp z h
  · intro z hz
    exact (((hasDerivAt_avg r (toO (hz0 z hz))).sub_const 1).const_mul (c^2)).const_add 1
  · intro z hz
    have hh := diff_scale_le (r := r+1) (by linarith) hc (hz0 z hz)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hr) hc.1
    convert! h using 1 <;> ring

theorem avg_sub_one_div_sq_mono {r x y : ℝ} (hr : 0 ≤ r)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (avg r x-1)/x^2 ≤ (avg r y-1)/y^2 := by
  let c := x/y
  have hy0 : 0 < y := hx.trans_le hxy
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.le hy0.le,(div_le_one₀ hy0).2 hxy⟩
  have he : c*y = x := div_mul_cancel₀ _ hy0.ne'
  have hh := avg_scale_le hr hc ⟨hy0.le,hy⟩
  rw [he, show c^2 = x^2/y^2 by exact div_pow _ _ _] at hh
  apply (div_le_iff₀ (sq_pos_of_pos hx)).2
  linarith only [hh, show x^2/y^2*(avg r y-1) = (avg r y-1)/y^2*x^2 by ring]

#print axioms avg_sub_one_div_sq_mono

end
end OSP.LeeNoel
