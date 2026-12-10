import MarcusCoord
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace OSP.MarcusSpectral
open OSP.MarcusMass InnerProductSpace
open scoped InnerProductSpace BigOperators
noncomputable section
local notation "V3" => EuclideanSpace ℂ (Fin 3)

variable {ι : Type*}

def cov (s : Finset ι) (x : ι → V3) : V3 →ₗ[ℂ] V3 :=
  ∑ i ∈ s, (rankOne ℂ (x i) (x i)).toLinearMap

theorem cov_apply (s : Finset ι) (x : ι → V3) (z : V3) :
    cov s x z = ∑ i ∈ s, ⟪x i,z⟫_ℂ • x i := by
  simp [cov, LinearMap.sum_apply]

theorem cov_symmetric (s : Finset ι) (x : ι → V3) :
    (cov s x).IsSymmetric := by
  intro u v
  simp only [cov_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]

theorem cov_quad (s : Finset ι) (x : ι → V3) (z : V3) :
    (⟪z,cov s x z⟫_ℂ).re = ∑ i ∈ s, overlap z (x i) := by
  rw [cov_apply,inner_sum]
  change Complex.reCLM (∑ i ∈ s, ⟪z,⟪x i,z⟫_ℂ • x i⟫_ℂ) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_smul_right, ← inner_conj_symm z (x i),Complex.mul_conj]
  change Complex.normSq ⟪x i,z⟫_ℂ = _
  exact Complex.normSq_eq_norm_sq _

theorem stdDim : Module.finrank ℂ V3=3 := finrank_euclideanSpace_fin

theorem cov_diagonal_energy (s : Finset ι) (x : ι → V3) (z : V3) :
    let h := cov_symmetric s x
    ∑ i ∈ s, overlap z (x i) =
      ∑ j : Fin 3, h.eigenvalues stdDim j * ‖(h.eigenvectorBasis stdDim).repr z j‖^2 := by
  dsimp only
  let h := cov_symmetric s x
  let R := (h.eigenvectorBasis stdDim).repr
  rw [← cov_quad]
  rw [← R.inner_map_map]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change Complex.reCLM (∑ j : Fin 3, R (cov s x z) j * (starRingEnd ℂ) (R z j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (R (cov s x z) j * (starRingEnd ℂ) (R z j)).re = _
  rw [h.eigenvectorBasis_apply_self_apply stdDim z j,mul_assoc,Complex.mul_conj]
  change (Complex.ofReal (h.eigenvalues stdDim j) * Complex.ofReal (Complex.normSq (R z j))).re = h.eigenvalues stdDim j * ‖R z j‖^2
  rw [← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def top (s : Finset ι) (x : ι → V3) : ℝ :=
  (cov_symmetric s x).eigenvalues stdDim 0 / s.card

theorem exists_leading (s : Finset ι) (hs : s.Nonempty) (x : ι → V3)
    (hx : ∀ i, ‖x i‖=1) :
    let l := top s x
    ∃ (w : V3), ‖w‖=1 ∧ 0≤l ∧ l≤1 ∧
      mean s (fun i => overlap w (x i))=l ∧
      ∀ z, l*overlap z w ≤ mean s (fun i => overlap z (x i)) := by
  let h := cov_symmetric s x
  let w := h.eigenvectorBasis stdDim 0
  dsimp only [top]
  let l := h.eigenvalues stdDim 0 / s.card
  have hw : ‖w‖=1 := (h.eigenvectorBasis stdDim).orthonormal.norm_eq_one 0
  have hcount : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have ev (j : Fin 3) : 0 ≤ h.eigenvalues stdDim j := by
    apply eigenvalue_nonneg_of_nonneg (h.hasEigenvalue_eigenvalues stdDim j)
    intro z
    change (⟪z,cov s x z⟫_ℂ).re ≥ 0
    rw [cov_quad]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have E : mean s (fun i => overlap w (x i)) = l := by
    unfold mean l
    rw [← cov_quad, inner_product_apply_eigenvector (h.apply_eigenvectorBasis stdDim 0),hw]
    norm_num
  have hb (i : ι) : overlap w (x i) ≤ 1 := by
    have H := norm_inner_le_norm (𝕜 := ℂ) (x i) w
    rw [hx i,hw,one_mul] at H
    exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (one_pow _)
  have hl : l ≤ 1 := by
    rw [← E]
    unfold mean
    apply (div_le_iff₀ hcount).2
    simpa using (Finset.sum_le_sum (s:=s) (fun i _ => hb i))
  refine ⟨w,hw,div_nonneg (ev 0) hcount.le,hl,E,?_⟩
  intro z
  have H := cov_diagonal_energy s x z
  change ∑ i ∈ s,overlap z (x i) =
    ∑ j : Fin 3, h.eigenvalues stdDim j * ‖(h.eigenvectorBasis stdDim).repr z j‖^2 at H
  unfold mean
  rw [div_mul_eq_mul_div,H]
  apply (div_le_div_iff_of_pos_right hcount).2
  have W : overlap z w = ‖(h.eigenvectorBasis stdDim).repr z 0‖^2 := by
    rw [overlap, OrthonormalBasis.repr_apply_apply]
  rw [W]
  exact Finset.single_le_sum (f := fun j : Fin 3 => h.eigenvalues stdDim j * ‖(h.eigenvectorBasis stdDim).repr z j‖^2)
    (fun j _ => mul_nonneg (ev j) (sq_nonneg _)) (Finset.mem_univ (0 : Fin 3))

theorem packets_mass_unconditional (s : Finset ι) (hs : s.Nonempty)
    (a b : ι × Fin 2 → ℂ) (hu : ∀ q, Complex.normSq (a q)+Complex.normSq (b q)=1) :
    let l := top s (OSP.MarcusCoord.packetVec a b)
    let L := loss s (OSP.MarcusPacket.mass a b)
    ∃ u v : ℂ, Complex.normSq u+Complex.normSq v=1 ∧
      l*max 0 (1-(Real.sqrt (1-l)+Real.sqrt L)^2) - L/2 ≤
        mean s (fun i => (Complex.normSq (OSP.MarcusAlignment.ip (a (i,0)) (b (i,0)) u v)+
          Complex.normSq (OSP.MarcusAlignment.ip (a (i,1)) (b (i,1)) u v))/2) := by
  obtain ⟨w,hw,h0,h1,he,hdom⟩ :=
    exists_leading s hs (OSP.MarcusCoord.packetVec a b)
      (fun i => OSP.MarcusCoord.packet_unit a b i hu)
  exact OSP.MarcusCoord.packets_aggregate_mass s hs a b hu w hw _ h0 he hdom

#print axioms exists_leading
#print axioms packets_mass_unconditional
end
end OSP.MarcusSpectral
