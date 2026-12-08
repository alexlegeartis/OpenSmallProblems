import CyclicIsolation

open scoped BigOperators
namespace OSP.HarmonicTuran

def shortShells (m : ℕ) := Finset.Icc 1 ((m-1)/2)

def shells (m : ℕ) := Finset.Icc 1 (m-1)

theorem shortShell_mem {m k : ℕ} :
    k ∈ shortShells m ↔ 1 ≤ k ∧ 2*k < m := by
  simp only [shortShells, Finset.mem_Icc]
  omega

theorem shells_mem {m k : ℕ} :
    k ∈ shells m ↔ 1 ≤ k ∧ k < m := by
  simp only [shells, Finset.mem_Icc]
  omega

theorem shell_fold {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ k ∈ shells m, ((m-k : ℕ) : ℝ) * f (min k (m-k))) =
      (m : ℝ) * (∑ k ∈ shortShells m, f k) +
        if 2 ∣ m then (m/2 : ℕ) * f (m/2) else 0 := by
  classical
  let g : ℕ → ℝ := fun k => ((m-k : ℕ) : ℝ) * f (min k (m-k))
  let short := shortShells m
  let long := (shells m).filter fun k => m < 2*k
  let mid := (shells m).filter fun k => 2*k = m
  have he : shells m = short ∪ long ∪ mid := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, shells_mem, short, shortShell_mem, long, mid]
    omega
  have dis1 : Disjoint short long := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have h₁ := (shortShell_mem.mp hk).2
    have h₂ := (Finset.mem_filter.mp hk').2
    omega
  have dis2 : Disjoint (short ∪ long) mid := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have h₁ := (Finset.mem_filter.mp hk').2
    rcases Finset.mem_union.mp hk with h | h
    · have h₂ := (shortShell_mem.mp h).2
      omega
    · have h₂ := (Finset.mem_filter.mp h).2
      omega
  have short_sum : (∑ k ∈ short, g k) = ∑ k ∈ short, ((m-k : ℕ) : ℝ) * f k := by
    apply Finset.sum_congr rfl
    intro k hk
    have h := (shortShell_mem.mp hk).2
    simp [g, min_eq_left (show k ≤ m-k by omega)]
  have long_sum : (∑ k ∈ long, g k) = ∑ k ∈ short, (k : ℝ) * f k := by
    refine Finset.sum_bij (fun k _ => m-k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hb, hl⟩ := Finset.mem_filter.mp hk
      have hh := shells_mem.mp hb
      exact shortShell_mem.mpr ⟨by omega,by omega⟩
    · intro j hj k hk heq
      have hj' := (shells_mem.mp (Finset.mem_filter.mp hj).1).2
      have hk' := (shells_mem.mp (Finset.mem_filter.mp hk).1).2
      omega
    · intro k hk
      obtain ⟨hp, hs⟩ := shortShell_mem.mp hk
      refine ⟨m-k,Finset.mem_filter.mpr ⟨shells_mem.mpr ⟨by omega,by omega⟩,by omega⟩,by omega⟩
    · intro k hk
      have hh := (Finset.mem_filter.mp hk).2
      simp [g, min_eq_right (show m-k ≤ k by omega)]
  have mid_sum : (∑ k ∈ mid, g k) =
        if 2 ∣ m then ((m/2 : ℕ) : ℝ) * f (m/2) else 0 := by
    by_cases h : 2 ∣ m
    · have hpar : 2*(m/2) = m := by have := Nat.mod_add_div m 2; rw [Nat.mod_eq_zero_of_dvd h] at this; omega
      have hf : mid = {m/2} := by
        ext k
        simp only [mid, Finset.mem_filter, shells_mem, Finset.mem_singleton]
        omega
      rw [hf, Finset.sum_singleton, if_pos h]
      have hsub : m-m/2 = m/2 := by omega
      simp [g,hsub]
    · have hf : mid = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        exact h ⟨k, (Finset.mem_filter.mp hk).2.symm⟩
      simp [hf,h]
  change (∑ k ∈ shells m, g k) = _
  rw [he, Finset.sum_union dis2, Finset.sum_union dis1, mid_sum, short_sum, long_sum]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h := (shortShell_mem.mp hk).2
  rw [Nat.cast_sub (show k ≤ m by omega)]
  ring


theorem cycle_as_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    cycleEnergy G = ∑ p ∈ increasingMissing G, harmonic (cyclicDistance p.1 p.2) := by
  classical
  unfold cycleEnergy increasingMissing
  symm
  rw [Finset.sum_filter]

theorem harmonic_scale (k r : ℕ) (hr : 0 < r) :
    (r : ℝ) * harmonic (k*r) = harmonic k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [harmonic]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold harmonic
  push_cast
  field_simp

theorem exact_cycle_value {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (hd : r ∣ n) :
    cycleEnergy (SimpleGraph.turanGraph n r) =
    ((n/r : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 ((n-1)/(2*r)), harmonic k) +
      (if 2*r ∣ n then 1 else 0) := by
  obtain ⟨m,hm⟩ := hd
  rw [Nat.mul_comm] at hm
  subst n
  have hm : 0 < m := by
    by_contra h
    have hz : m = 0 := by omega
    simp [hz] at hn
  have hq : (m*r-1)/r = m-1 := by
    apply Nat.div_eq_of_lt_le
    · have hmr := Nat.mul_pos hm hr
      have hs : (m-1)*r + r = m*r := by
        calc
          _ = (m-1)*r + 1*r := by simp
          _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have := Nat.mul_pos hm hr
      omega
  have hq' : (m*r-1)/(2*r) = (m-1)/2 := by
    rw [Nat.mul_comm 2 r, ← Nat.div_div_eq_div_mul, hq]
  have hpar : 2*r ∣ m*r ↔ 2 ∣ m := by
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k, Nat.eq_of_mul_eq_mul_right hr ?_⟩
      rw [hk]
      ac_rfl
    · rintro ⟨k,rfl⟩
      exact ⟨k,by ac_rfl⟩
  rw [cycle_as_sum]
  have hg (p : Fin (m*r) × Fin (m*r)) : cyclicDistance p.1 p.2 =
      min (p.2.val-p.1.val) (m*r-(p.2.val-p.1.val)) := rfl
  simp only [hg]
  rw [sum_turan_gaps hr (fun g => harmonic (min g (m*r-g))), hq, hq',
    Nat.mul_div_cancel _ hr]
  simp only [hpar]
  let f : ℕ → ℝ := fun k => harmonic (k*r)
  have he : (∑ k ∈ Finset.Icc 1 (m-1), ((m*r-k*r : ℕ) : ℝ) *
      harmonic (min (k*r) (m*r-k*r))) =
      (r : ℝ) * (∑ k ∈ shells m, ((m-k : ℕ) : ℝ) * f (min k (m-k))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Nat.sub_mul]
    have hmin : min (k*r) ((m-k)*r) = min k (m-k)*r := by
      by_cases h : k ≤ m-k
      · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right r h)]
      · have h' : m-k ≤ k := Nat.le_of_not_ge h
        rw [min_eq_right h', min_eq_right (Nat.mul_le_mul_right r h')]
    rw [hmin, Nat.cast_mul]
    unfold f
    ring
  rw [he, shell_fold hm f, mul_add]
  have hl : (r : ℝ) * ((m : ℝ) * ∑ k ∈ shortShells m, f k) =
      (m : ℝ) * ∑ k ∈ Finset.Icc 1 ((m-1)/2), harmonic k := by
    rw [← mul_assoc, mul_comm (r : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact harmonic_scale k r hr
  rw [hl]
  congr 1
  by_cases h : 2 ∣ m
  · rw [if_pos h,if_pos h]
    rw [mul_left_comm]
    unfold f
    rw [harmonic_scale (m/2) r hr]
    have hh : (0 : ℝ) < ((m/2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m/2 by obtain ⟨k,hk⟩ := h; omega)
    simp only [harmonic, mul_one_div, div_self hh.ne']
  · simp [h]

#print axioms exact_cycle_value
end OSP.HarmonicTuran
