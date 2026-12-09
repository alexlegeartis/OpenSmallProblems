import Green25Main

open scoped BigOperators
namespace OSP.Green25

theorem good_zmod_card (H m d : ℕ) [NeZero (H*(2^m)^d)] (δ u : ℝ) :
    (goodResidues (H*(2^m)^d) m d δ ((d:ℝ)/4) (Real.sqrt (d*u))).card =
      (goodFin H m d δ u).card := by
  classical
  unfold goodFin goodResidues
  let P (x : Fin (H*(2^m)^d)) :=
    ∀ k, 1 ≤ k → k+1 ≤ m → normAt m d x.val k ≤ (d:ℝ)/4+Real.sqrt (d*u) ∧
      (closeCount m d x.val k δ : ℝ) ≤ 8*δ*(d:ℝ)
  exact count_equiv_filter (zmodFin _) P

/-- The full quantitative finite theorem, with elementary real parameter inequalities. -/
theorem multiscale_finite_bound (N H m d L t : ℕ) (hH : 0 < H) (hm : 2 ≤ m) (hd : 0 < d)
    (hNM : N ≤ H*(2^m)^d) (hL : H*(2^m)^d < 2^L)
    (δ u : ℝ) (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hbal : 2*Real.sqrt (d*u) ≤ 3*δ^2*(d:ℝ)) (ht : 19*δ*(d:ℝ) ≤ t)
    (hprob : ((m-1 : ℕ) : ℝ)*(Real.exp (-8*u)+Real.exp (-δ*d)) ≤ 1/2) :
    let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
    ∃ J : Finset ℕ, J.card ≤ L ∧ ∃ c : Fin N → CompoundPalette J H d m S,
      ((sameColorSums c).card : ℝ) ≤
        2*(L:ℝ)*((m-1:ℕ):ℝ)*(H*(2^m)^d:ℕ)*Real.exp (-8*u) := by
  classical
  let M : ℕ := H*(2^m)^d
  have hM : 0 < M := by positivity
  let _ : NeZero M := ⟨hM.ne'⟩
  have hG : M ≤ 2*(goodResidues M m d δ ((d:ℝ)/4) (Real.sqrt (d*u))).card := by
    change H*(2^m)^d ≤ 2*(goodResidues (H*(2^m)^d) m d δ ((d:ℝ)/4) (Real.sqrt (d*u))).card
    rw [good_zmod_card]
    exact good_fin_half H m d hd δ u hδ hu hprob
  let b : ℕ := ⌊(M:ℝ)*Real.exp (-8*u)⌋₊
  have hrare (k : ℕ) (hk : 1 ≤ k) (hkm : k+1 ≤ m) :
      ((Finset.range M).filter fun r => normAt m d r k ≤ (d:ℝ)/4-Real.sqrt (d*u)).card ≤ b := by
    apply Nat.le_floor
    rw [range_count_from_fin]
    exact residue_rare_count H m d k hkm hd u hu
  obtain ⟨J,hJ,c,hc⟩ := finite_counterexample_of_counts N M H m d t b L δ ((d:ℝ)/4)
    (Real.sqrt (d*u)) hNM (by simp [M,Nat.mul_comm]) hm hδ hbal ht hL hG hrare
  refine ⟨J,hJ,c,?_⟩
  have hc' : ((sameColorSums c).card:ℝ) ≤ 2*(L:ℝ)*((m-1:ℕ):ℝ)*(b:ℝ) := by exact_mod_cast hc
  have hb : (b:ℝ) ≤ (M:ℝ)*Real.exp (-8*u) := Nat.floor_le (by positivity)
  exact hc'.trans (by
    rw [mul_assoc (2*(L:ℝ)*((m-1:ℕ):ℝ)) (M:ℝ)]
    exact mul_le_mul_of_nonneg_left hb (by positivity))

#print axioms multiscale_finite_bound
end OSP.Green25
