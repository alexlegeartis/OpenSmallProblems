import MarcusSpectralPoly
open scoped BigOperators InnerProductSpace
open InnerProductSpace OSP.MarcusMass OSP.MarcusSpectral OSP.MarcusSpectralPoly

namespace OSP.MarcusSpectralMomentBridge
noncomputable section
local notation "V3" => EuclideanSpace ℂ (Fin 3)
variable {ι : Type*}

def fraction (s : Finset ι) (x : ι → V3) (j : Fin 3) : ℝ :=
  (cov_symmetric s x).eigenvalues stdDim j / s.card

theorem spectrum_sum (s : Finset ι) (x : ι → V3)
    (hu : ∀ i ∈ s, ‖x i‖=1) :
    ∑ j : Fin 3, (cov_symmetric s x).eigenvalues stdDim j = s.card := by
  let h := cov_symmetric s x
  let B := h.eigenvectorBasis stdDim
  change ∑ j : Fin 3, h.eigenvalues stdDim j = s.card
  have E (j : Fin 3) : h.eigenvalues stdDim j = ∑ i ∈ s, overlap (B j) (x i) := by
    rw [← cov_quad, inner_product_apply_eigenvector (h.apply_eigenvectorBasis stdDim j)]
    change h.eigenvalues stdDim j = ((h.eigenvalues stdDim j : ℂ) * (‖B j‖ : ℂ)^2).re
    rw [B.orthonormal.norm_eq_one]
    simp
  simp_rw [E]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ s, ‖x i‖^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have N : ‖B.repr (x i)‖^2 = ‖x i‖^2 := by rw [B.repr.norm_map]
      rw [PiLp.norm_sq_eq_of_L2] at N
      rw [← N]
      apply Finset.sum_congr rfl
      intro j hj
      rw [overlap,OrthonormalBasis.repr_apply_apply, norm_inner_symm (x i) (B j)]
    _ = s.card := by
      calc
        _ = ∑ i ∈ s, (1:ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hu i hi, one_pow]
        _ = s.card := by simp

theorem normalized_poly (s : Finset ι) (hs : s.Nonempty) (x : ι → V3)
    (hu : ∀ i ∈ s, ‖x i‖=1) (n : ℕ) (hn : n≤6) :
    triple n (fraction s x 0) (fraction s x 1) (fraction s x 2) ≤
      pair n (max (fraction s x 0) (1/2)) (1-max (fraction s x 0) (1/2)) := by
  let h := cov_symmetric s x
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have pos (j : Fin 3) : 0 ≤ fraction s x j := by
    apply div_nonneg _ hc.le
    apply eigenvalue_nonneg_of_nonneg (h.hasEigenvalue_eigenvalues stdDim j)
    intro z
    change (⟪z,cov s x z⟫_ℂ).re ≥ 0
    rw [cov_quad]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have largest (j : Fin 3) : fraction s x j ≤ fraction s x 0 := by
    exact (div_le_div_iff_of_pos_right hc).2 (h.eigenvalues_antitone stdDim (Fin.zero_le j))
  have norm : ∑ j : Fin 3, fraction s x j = 1 := by
    unfold fraction
    rw [← Finset.sum_div, spectrum_sum s x hu, div_self hc.ne']
  have norm' : fraction s x 0 + fraction s x 1 + fraction s x 2 = 1 := by
    convert norm using 1
    rw [Fin.sum_univ_three]
  exact triple_bound n hn _ _ _ (pos 0) (pos 1) (pos 2) (largest 1) (largest 2) norm'

theorem prod_overlap_le (s : Finset ι) (hs : s.Nonempty) (x : ι → V3) (z : V3) :
    ∏ i ∈ s, overlap z (x i) ≤
      (∑ j : Fin 3, fraction s x j *
        ‖((cov_symmetric s x).eigenvectorBasis stdDim).repr z j‖^2)^s.card := by
  let g (i : ι) := overlap z (x i)
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have h0 (i : ι) : 0 ≤ g i := sq_nonneg _
  have H := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) g
    (fun _ _ => zero_le_one) (by simpa using hc) (fun i _ => h0 i)
  have HH : (∏ i ∈ s, g i) ^ ((s.card:ℝ)⁻¹) ≤ mean s g := by
    simpa [mean,one_div] using H
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => h0 i)) _) HH s.card
  rw [← Real.rpow_natCast ((∏ i ∈ s, g i) ^ ((s.card:ℝ)⁻¹)),
    ← Real.rpow_mul (Finset.prod_nonneg (fun i _ => h0 i))] at hp
  rw [inv_mul_cancel₀ hc.ne',Real.rpow_one] at hp
  have he : mean s g = ∑ j : Fin 3, fraction s x j *
        ‖((cov_symmetric s x).eigenvectorBasis stdDim).repr z j‖^2 := by
    unfold mean g
    rw [cov_diagonal_energy,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    unfold fraction
    ring
  simpa only [he,g] using hp

#print axioms normalized_poly
#print axioms prod_overlap_le
end
end OSP.MarcusSpectralMomentBridge
