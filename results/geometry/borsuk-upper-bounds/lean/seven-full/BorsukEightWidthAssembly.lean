import BorsukEightWidthPatterns

open scoped BigOperators

namespace BorsukEightWidthAssembly
open BorsukSevenWidthSimplex
open BorsukEightSimplexWeights
open BorsukEightWidthPatterns
noncomputable section

lemma point_succ (i j : Fin 8) (S V u : ℝ) (k : Fin 7) :
    point i j S V u k.succ = -u + vertex S i k - vertex V j k := by
  simp only [point, Fin.cases_succ, vertex, Fin.ext_iff, Fin.val_succ]

theorem centered_width {d e : Fin 7 → ℝ} {V S u B : ℝ} (hv : 0 < V)
    (hs : 0 < S) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hdS : ∑ i, d i ≤ V) (heS : ∑ i, e i ≤ S)
    (hvertex : ∀ i j : Fin 8, 2 * centeredEnergy (point i j S V u) < B) :
    2 * centeredEnergy (Fin.cases 0 (fun j => -u - d j + e j) : Fin 8 → ℝ) < B := by
  classical
  let g := fun i j => point i j S V u
  let f := fun k : Fin 8 × Fin 8 => centeredEnergy (g k.1 k.2)
  let A := Finset.univ.image f
  have hA : A.Nonempty := ⟨f (0,0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let M := A.max' hA
  have hV (i j : Fin 8) : centeredEnergy (g i j) ≤ M :=
    Finset.le_max' A (f (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hM : 2*M < B := by
    obtain ⟨ij, _, h⟩ := Finset.mem_image.mp (Finset.max'_mem A hA)
    rw [show M = f ij from h.symm]
    exact hvertex ij.1 ij.2
  have hmix := mixed_le_of_vertices (weights e S) (weights d V) g M
    (weights_nonneg hs he heS) (weights_nonneg hv hd hdS) (weights_sum _) (weights_sum _) hV
  have hm : (fun k => ∑ i, weights e S i * ∑ j, weights d V j * g i j k) =
      (Fin.cases 0 (fun j => -u - d j + e j) : Fin 8 → ℝ) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [g, point]
    · simp only [Fin.cases_succ, g, point_succ]
      have hinner (i : Fin 8) :
          (∑ j, weights d V j * (-u + vertex S i l - vertex V j l)) =
            -u + vertex S i l - d l := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weights_sum, one_mul,
          mix_vertex hv.ne']
      simp_rw [hinner, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mix_vertex hs.ne', ← Finset.sum_mul, weights_sum, one_mul]
      ring
  rw [hm] at hmix
  linarith only [hmix,hM]

#print axioms centered_width
end
end BorsukEightWidthAssembly
