import BrannenCore
open scoped BigOperators
namespace OSP.Brannen

def centeredAt (n : ℕ) (c : Fin (n+1) → ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | c+x ∈ simplexSection n ∧ c-x ∈ simplexSection n}

theorem centeredAt_iff {n : ℕ} {c x : Fin (n+1) → ℝ} (hc : (∑ i, c i) = 0) :
    x ∈ centeredAt n c ↔ (∑ i, x i) = 0 ∧ ∀ i, |x i| ≤ 1-c i := by
  change (((∑ i, (c+x) i) = 0 ∧ _) ∧ ((∑ i, (c-x) i) = 0 ∧ _)) ↔ _
  simp only [Pi.add_apply,Pi.sub_apply, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hc, zero_add, zero_sub, neg_eq_zero]
  change (((∑ i, x i) = 0 ∧ (∀ i, c i + x i ≤ 1)) ∧
    ((∑ i, x i) = 0 ∧ (∀ i, c i - x i ≤ 1))) ↔ _
  constructor
  · rintro ⟨⟨h, ha⟩, ⟨_, hb⟩⟩
    exact ⟨h,fun i => abs_le.mpr ⟨by linarith [hb i], by linarith [ha i]⟩⟩
  · rintro ⟨h, ha⟩
    exact ⟨⟨h,fun i => by linarith [(abs_le.mp (ha i)).2]⟩,
      ⟨h,fun i => by linarith [(abs_le.mp (ha i)).1]⟩⟩

theorem centeredAt_zero (n : ℕ) : centeredAt n 0 = centeredSection n := by
  ext x
  change (0+x ∈ simplexSection n ∧ 0-x ∈ simplexSection n) ↔
    (x ∈ simplexSection n ∧ -x ∈ simplexSection n)
  simp

-- Any weights are allowed. This is inclusion of a finite Minkowski
-- average, not a Brunn–Minkowski inequality or an axiom about volume.
theorem centeredAt_weighted {n : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (c x : ι → Fin (n+1) → ℝ)
    (hc : ∀ j, ∑ i, c j i = 0)
    (hx : ∀ j, x j ∈ centeredAt n (c j)) :
    (fun i => ∑ j, w j * x j i) ∈ centeredAt n (fun i => ∑ j, w j * c j i) := by
  have hh : ∀ j, (∑ i, x j i) = 0 ∧ ∀ i, |x j i| ≤ 1-c j i :=
    fun j => (centeredAt_iff (hc j)).mp (hx j)
  have hzero (f : ι → Fin (n+1) → ℝ) (hf : ∀ j, ∑ i, f j i = 0) :
      ∑ i, ∑ j, w j * f j i = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hf,mul_zero,Finset.sum_const_zero]
  apply (centeredAt_iff (hzero c hc)).mpr
  refine ⟨hzero x (fun j => (hh j).1), fun i => ?_⟩
  calc
    |∑ j, w j * x j i| ≤ ∑ j, |w j * x j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * (1-c j i) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left ((hh j).2 i) (hw j)
    _ = 1-∑ j, w j * c j i := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs]


theorem average_rotated_centers {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : ∑ i, c i = 0)
    (x : Fin (n+1) → Fin (n+1) → ℝ)
    (hx : ∀ j, x j ∈ centeredAt n (fun i => c (i+j))) :
    (fun i => ∑ j, (1 / (n+1 : ℝ)) * x j i) ∈ centeredSection n := by
  have hnn : (0 : ℝ) < n+1 := by positivity
  have hr (j : Fin (n+1)) : ∑ i, c (i+j) = 0 := by
    rw [← hc]
    exact Equiv.sum_comp (Equiv.addRight j) c
  have hcl (i : Fin (n+1)) : ∑ j, (1/(n+1 : ℝ))*c (i+j) = 0 := by
    rw [← Finset.mul_sum]
    have he : ∑ j, c (i+j) = 0 := by
      rw [← hc]
      exact Equiv.sum_comp (Equiv.addLeft i) c
    rw [he,mul_zero]
  have hweights : ∑ _j : Fin (n+1), (1/(n+1 : ℝ)) = 1 := by
    simp [ne_of_gt hnn]
  have h := centeredAt_weighted (fun _ : Fin (n+1) => (1/(n+1 : ℝ)))
    (fun _ => by positivity) hweights (fun j i => c (i+j)) x hr hx
  have hfc : (fun i => ∑ j, (1/(n+1 : ℝ))*c (i+j)) = 0 := funext hcl
  rw [hfc, centeredAt_zero] at h
  exact h

#print axioms average_rotated_centers
#print axioms centeredAt_weighted
end OSP.Brannen
