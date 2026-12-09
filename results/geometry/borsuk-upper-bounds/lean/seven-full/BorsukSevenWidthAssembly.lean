import BorsukSevenWidthPatterns

open scoped BigOperators

namespace BorsukSevenWidthAssembly
open BorsukSevenWidthCorners
open BorsukSevenWidthSimplex
open BorsukSevenSimplexWeights
open BorsukSevenWidthPatterns
noncomputable section

lemma point_succ (i j : Fin 7) (S V u : ℝ) (k : Fin 6) :
    point i j S V u k.succ = -u + vertex S i k - vertex V j k := by
  simp only [point, Fin.cases_succ, vertex, Fin.ext_iff, Fin.val_succ]

lemma vertex_bound (i j : Fin 7) {t u : ℝ} (ht₀ : 7 ≤ t) (ht₁ : t ≤ 5000/571)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 549/10000) :
    2 * centeredEnergy (point i j (s t u) (v t) u) < (715/1000)^2 * (2 - ell*t) := by
  rw [vertex_energy]
  let ii : Fin 2 := if i.val = 0 then 0 else 1
  let jj : Fin 3 := if j.val = 0 then 0 else if i.val = 0 ∨ i.val = j.val then 1 else 2
  have h := width_gap ii jj ht₀ ht₁ hu₀ hu₁
  unfold gap at h
  have h1 : w1 ii jj t u = -u + first i (s t u) - negFirst i j (v t) := by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hij : i.val = j.val <;>
      simp [w1, first, negFirst, ii, jj, hi, hj, hij]
  have h2 : w2 jj t u = -u - negSecond i j (v t) := by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hij : i.val = j.val <;>
      simp [w2, negSecond, jj, hi, hj, hij]
  rw [h1,h2] at h
  exact sub_neg.mp h

theorem centered_width {d e : Fin 6 → ℝ} {t u : ℝ} (ht₀ : 7 ≤ t)
    (ht₁ : t ≤ 5000/571) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 549/10000)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hdS : ∑ i, d i ≤ v t) (heS : ∑ i, e i ≤ s t u) :
    2 * centeredEnergy (Fin.cases 0 (fun j => -u - d j + e j) : Fin 7 → ℝ) <
      (715/1000)^2 * (2 - ell*t) := by
  classical
  have hv : 0 < v t := by
    unfold v ell
    linarith only [ht₁]
  have ha : 0 ≤ a t := by
    unfold a
    linarith only [ht₀]
  have hs : 0 < s t u := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu₀) hv
  let g := fun i j => point i j (s t u) (v t) u
  let f := fun k : Fin 7 × Fin 7 => centeredEnergy (g k.1 k.2)
  let A := Finset.univ.image f
  have hA : A.Nonempty := ⟨f (0,0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let M := A.max' hA
  have hV (i j : Fin 7) : centeredEnergy (g i j) ≤ M :=
    Finset.le_max' A (f (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hM : 2*M < (715/1000)^2 * (2-ell*t) := by
    obtain ⟨ij, _, h⟩ := Finset.mem_image.mp (Finset.max'_mem A hA)
    rw [show M = f ij from h.symm]
    exact vertex_bound ij.1 ij.2 ht₀ ht₁ hu₀ hu₁
  have hmix := mixed_le_of_vertices (weights e (s t u)) (weights d (v t)) g M
    (weights_nonneg hs he heS) (weights_nonneg hv hd hdS) (weights_sum _) (weights_sum _) hV
  have hm : (fun k => ∑ i, weights e (s t u) i * ∑ j, weights d (v t) j * g i j k) =
      (Fin.cases 0 (fun j => -u - d j + e j) : Fin 7 → ℝ) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [g, point]
    · simp only [Fin.cases_succ, g, point_succ]
      have hinner (i : Fin 7) :
          (∑ j, weights d (v t) j * (-u + vertex (s t u) i l - vertex (v t) j l)) =
            -u + vertex (s t u) i l - d l := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weights_sum, one_mul,
          mix_vertex hv.ne']
      simp_rw [hinner, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mix_vertex hs.ne', ← Finset.sum_mul, weights_sum, one_mul]
      ring
  rw [hm] at hmix
  linarith only [hmix,hM]

#print axioms centered_width
end
end BorsukSevenWidthAssembly
