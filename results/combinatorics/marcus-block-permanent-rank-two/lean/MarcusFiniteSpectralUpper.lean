import MarcusFinitePositive
open scoped BigOperators InnerProductSpace
open InnerProductSpace OSP.MarcusSpectral OSP.MarcusMass OSP.MarcusSpectralPoly
open OSP.MarcusFiniteGaussian OSP.MarcusFinitePositive OSP.MarcusRadialNodes OSP.MarcusFiniteQuadratic
open OSP.MarcusSpectralMomentBridge

namespace OSP.MarcusFiniteSpectralUpper
noncomputable section
local notation "V3" => EuclideanSpace ℂ (Fin 3)

def tripleEquiv : (Fin 3 → Sample) ≃ (Sample × (Sample × Sample)) where
  toFun w := (w 1,w 0,w 2)
  invFun v := ![v.2.1,v.1,v.2.2]
  left_inv w := by funext j; fin_cases j <;> rfl
  right_inv v := by rcases v with ⟨j,i,k⟩; rfl

theorem mean_radial (f : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    meanR (fun w : Fin 3 → Sample => f (w 1).1 (w 0).1 (w 2).1) =
      radial (fun j => radial (fun i => radial (fun k => f j i k))) := by
  unfold meanR
  calc
    _ = ∑ v : Sample × (Sample × Sample), (mass v.1.1/7) *
        ((mass v.2.1.1/7) * ((mass v.2.2.1/7) * f v.1.1 v.2.1.1 v.2.2.1)) := by
      apply Fintype.sum_equiv tripleEquiv
      intro w
      rw [weightR,Fin.prod_univ_three]
      change _ = (mass (w 1).1/7)*((mass (w 0).1/7)*
        ((mass (w 2).1/7)*f (w 1).1 (w 0).1 (w 2).1))
      ring
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have h (x y : Sample) :
          (∑ z : Sample, (mass z.1/7)*f x.1 y.1 z.1) = radial (fun k => f x.1 y.1 k) :=
        phase_remove _
      simp_rw [h]
      have h2 (x : Sample) :
          (∑ y : Sample, (mass y.1/7)*radial (fun k => f x.1 y.1 k)) =
            radial (fun i => radial (fun k => f x.1 i k)) :=
        phase_remove (fun i => radial (fun k => f x.1 i k))
      simp_rw [h2]
      exact phase_remove (fun j => radial (fun i => radial (fun k => f j i k)))

theorem mean_spectral (a b c : ℝ) (n : ℕ) (hn : n≤6) :
    meanR (fun w : Fin 3 → Sample =>
      (a * Complex.normSq (sample (w 0)) +
       b * Complex.normSq (sample (w 1)) +
       c * Complex.normSq (sample (w 2)))^n) =
      (n.factorial:ℝ) * triple n a b c := by
  simp_rw [sample_normSq]
  have H := mean_radial (fun j i k => (a * node i + b * node j + c * node k)^n)
  rw [H]
  simpa only [add_comm, add_left_comm, add_assoc] using radial_triple a b c n hn

variable {α : Type*} [Fintype α] [DecidableEq α]

def gramPermanent (x : α → V3) : ℝ :=
  (∑ e : Equiv.Perm α, ∏ i, ⟪x i, x (e i)⟫_ℂ).re

theorem upper (x : α → V3) (hu : ∀ i, ‖x i‖=1)
    (hp : 0 < Fintype.card α) (hn : Fintype.card α ≤ 6) :
    let l := fraction Finset.univ x 0
    gramPermanent x ≤ (Fintype.card α).factorial *
      pair (Fintype.card α) (max l (1/2)) (1-max l (1/2)) := by
  let s : Finset α := Finset.univ
  let B := (cov_symmetric s x).eigenvectorBasis stdDim
  let point (w : Fin 3 → Sample) : V3 := B.repr.symm (WithLp.toLp 2 (fun j => sample (w j)))
  let coef (i : α) (j : Fin 3) : ℂ := (starRingEnd ℂ) (B.repr (x i) j)
  have Cin (i j : α) : (∑ k, coef i k * (starRingEnd ℂ) (coef j k)) = ⟪x i,x j⟫_ℂ := by
    rw [← B.repr.inner_map_map,EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_congr rfl
    intro k hk
    simp [coef,mul_comm]
  have Cpoint (i : α) (w : Fin 3 → Sample) :
      (∑ j, coef i j * sample (w j)) = ⟪x i,point w⟫_ℂ := by
    rw [← B.repr.inner_map_map,EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_congr rfl
    intro j hj
    simp [coef,point,mul_comm]
  have G := meanR_gram coef hn
  simp_rw [Cin,Cpoint,map_prod,Complex.normSq_eq_norm_sq] at G
  change meanR (fun w : Fin 3 → Sample => ∏ i, overlap (point w) (x i)) = gramPermanent x at G
  have H (w : Fin 3 → Sample) :
    (∏ i, overlap (point w) (x i)) ≤
      (fraction s x 0 * Complex.normSq (sample (w 0)) +
       fraction s x 1 * Complex.normSq (sample (w 1)) +
       fraction s x 2 * Complex.normSq (sample (w 2)))^(Fintype.card α) := by
    have H := OSP.MarcusSpectralMomentBridge.prod_overlap_le s
      (Finset.card_pos.mp (by simpa [s] using hp)) x (point w)
    simpa [s,point,B,Fin.sum_univ_three,Complex.normSq_eq_norm_sq] using H
  dsimp only
  rw [← G]
  exact (meanR_mono H).trans (by
    rw [mean_spectral _ _ _ _ hn]
    exact mul_le_mul_of_nonneg_left (OSP.MarcusSpectralMomentBridge.normalized_poly s
      (Finset.card_pos.mp (by simpa [s] using hp)) x (fun i _ => hu i) _ hn) (by positivity))

#print axioms upper

#print axioms mean_spectral
end
end OSP.MarcusFiniteSpectralUpper
