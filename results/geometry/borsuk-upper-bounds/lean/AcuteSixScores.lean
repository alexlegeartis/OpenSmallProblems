import AcuteSixCross
open scoped BigOperators
namespace OSP.Borsuk

theorem even_score_le_abs {m : ℕ} (x e : Fin m → ℝ)
    (he : ∀ i, (e i)^2=1) : (∑ i,e i*x i) ≤ ∑ i,|x i| := by
  apply Finset.sum_le_sum
  intro i _
  rcases sq_eq_one_iff.mp (he i) with h|h
  · simpa [h] using le_abs_self (x i)
  · simpa [h] using neg_le_abs (x i)

theorem even_score_le_abs_sub_twice {m : ℕ} (x e : Fin m → ℝ) {c : ℝ}
    (he : ∀ i, (e i)^2=1) (hp : (∏ i,e i)=1)
    (hs : (∏ i,coordSign x i) = -1) (hc : ∀ i, c ≤ |x i|) :
    (∑ i,e i*x i) ≤ (∑ i,|x i|)-2*c := by
  classical
  have hj : ∃ j, e j ≠ coordSign x j := by
    by_contra! hn
    have h := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl
      (fun i _ => hn i)
    rw [hp,hs] at h
    norm_num at h
  obtain ⟨j,hj⟩ := hj
  have hsig : e j = -coordSign x j := by
    rcases sq_eq_one_iff.mp (he j) with h|h <;>
      rcases sq_eq_one_iff.mp (coordSign_sq x j) with d|d <;>
      first | exact (hj (h.trans d.symm)).elim | linarith
  have hpoint : e j*x j = -|x j| := by
    rw [hsig,neg_mul,coordSign_abs]
  have hu := Finset.sum_erase_add Finset.univ (fun i => e i*x i) (Finset.mem_univ j)
  have hv := Finset.sum_erase_add Finset.univ (fun i => |x i|) (Finset.mem_univ j)
  have hrest : (∑ i ∈ Finset.univ.erase j,e i*x i) ≤ ∑ i ∈ Finset.univ.erase j,|x i| := by
    apply Finset.sum_le_sum
    intro i _
    rcases sq_eq_one_iff.mp (he i) with h|h
    · simpa [h] using le_abs_self (x i)
    · simpa [h] using neg_le_abs (x i)
  linarith only [hu,hv,hpoint,hrest,hc j]

theorem score_flip_min {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    (∑ i, flipAt (coordSign x) j i * x i) = (∑ i,|x i|)-2*|x j| := by
  classical
  have he := Finset.sum_erase_add Finset.univ
    (fun i => flipAt (coordSign x) j i*x i) (Finset.mem_univ j)
  have hx := Finset.sum_erase_add Finset.univ (fun i => |x i|) (Finset.mem_univ j)
  have hrest : (∑ i ∈ Finset.univ.erase j,flipAt (coordSign x) j i*x i) =
      ∑ i ∈ Finset.univ.erase j,|x i| := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [flipAt,(Finset.mem_erase.mp hi).1,coordSign_abs]
  have hj : flipAt (coordSign x) j j*x j = -|x j| := by simp [flipAt,coordSign_abs]
  rw [hrest,hj] at he
  linarith only [he,hx]

#print axioms even_score_le_abs_sub_twice
#print axioms score_flip_min
end OSP.Borsuk
