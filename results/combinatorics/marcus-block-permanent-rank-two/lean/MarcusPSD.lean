import MarcusRankTwoEndpoint
import Mathlib.Analysis.Matrix.PosDef
open scoped BigOperators ComplexOrder
open Matrix OSP.MarcusLarge OSP.MarcusRankTwoEndpoint
namespace OSP.MarcusPSD
noncomputable section

theorem gram_two_of_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (h : A.PosSemidef) (hr : A.rank ≤ 2) :
    ∃ a b : ι → ℂ, ∀ i j, A i j = gram a b i j := by
  classical
  let l := h.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := h.isHermitian.eigenvectorUnitary
  let J := {x // l x ≠ 0}
  have hj : Fintype.card J ≤ Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    exact h.isHermitian.rank_eq_card_non_zero_eigs ▸ hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hj
  let z (i : ι) (k : ι) : ℂ := U i k * (Real.sqrt (l k):ℂ)
  have zGram (i j : ι) : A i j = ∑ k, z i k * (starRingEnd ℂ) (z j k) := by
    have H := congrFun (congrFun h.isHermitian.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply] at H
    change A i j = (U * Matrix.diagonal (fun k => (l k:ℂ)) * star U) i j at H
    rw [H,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mul_diagonal,Matrix.star_apply,z,map_mul, ← starRingEnd_apply,
      Complex.conj_ofReal]
    have K : (Real.sqrt (l k):ℂ)*(Real.sqrt (l k):ℂ) = (l k:ℂ) := by
      rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (h.eigenvalues_nonneg k)]
    linear_combination U i k * (starRingEnd ℂ) (U j k) * (-K)
  let pad (i : ι) (k : Fin 2) : ℂ :=
    if hk : ∃ t : J, e t=k then z i (Classical.choose hk).1 else 0
  have E (i : ι) (t : J) : pad i (e t) = z i t.1 := by
    unfold pad
    rw [dif_pos (show ∃ s : J, e s=e t from ⟨t,rfl⟩)]
    congr 2
    exact e.injective (Classical.choose_spec (show ∃ s : J, e s=e t from ⟨t,rfl⟩))
  refine ⟨fun i => pad i 0,fun i => pad i 1,?_⟩
  intro i j
  rw [zGram]
  have F : (∑ k : ι, z i k * (starRingEnd ℂ) (z j k)) =
      ∑ k : J, z i k.1 * (starRingEnd ℂ) (z j k.1) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun k => l k≠0)) (fun k => by simp) (fun k => z i k * (starRingEnd ℂ) (z j k))]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hK
    have hz : l k=0 := by simpa using hK
    simp [z,hz]
  rw [F]
  let f (k : Fin 2) : ℂ := pad i k * (starRingEnd ℂ) (pad j k)
  change _ = f 0+f 1
  rw [← Fin.sum_univ_two f]
  calc
    _ = ∑ k : J, f (e k) := by simp [f,E]
    _ = ∑ k ∈ Finset.univ.map e, f k := by rw [Finset.sum_map]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hh : ¬∃ t : J, e t=k := by simpa using hk
      simp [f,pad,hh]

theorem marcus_psd_rank_two {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (external : TubbenhauerSmall (α:=α) (β:=β))
    (A : Matrix (α × β) (α × β) ℂ) (h : A.PosSemidef) (hr : A.rank ≤ 2) :
    (per (packets A)).re ≤ (per A).re ∧
    (per (packets A)).im=0 ∧ (per A).im=0 := by
  obtain ⟨a,b,G⟩ := gram_two_of_psd A h hr
  have E : A = gram a b := funext (fun i => funext (G i))
  rw [E]
  exact rank_two_all external a b

#print axioms marcus_psd_rank_two
#print axioms gram_two_of_psd
end
end OSP.MarcusPSD
