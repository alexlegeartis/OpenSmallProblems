import MarcusFiniteQuadratic
open scoped BigOperators
open OSP.MarcusFiniteGaussian OSP.MarcusFiniteGram OSP.MarcusRadialNodes OSP.MarcusFiniteQuadratic

namespace OSP.MarcusFinitePositive
noncomputable section
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

def weightR (w : κ → Sample) : ℝ := ∏ j, mass (w j).1 / 7

def meanR (f : (κ → Sample) → ℝ) : ℝ := ∑ w, weightR w * f w

theorem meanR_mono {f g : (κ → Sample) → ℝ} (h : ∀ w, f w ≤ g w) :
    meanR f ≤ meanR g := by
  apply Finset.sum_le_sum
  intro w hw
  exact mul_le_mul_of_nonneg_left (h w) (Finset.prod_nonneg (fun j _ => by
    exact div_nonneg (mass_pos (w j).1).le (by norm_num)))

theorem meanR_eq (f : (κ → Sample) → ℝ) :
    (meanR f : ℂ) = expectation (fun w => (f w : ℂ)) := by
  simp [meanR,weightR,expectation,massC, Complex.ofReal_sum]

theorem root_norm : ‖root‖=1 := by
  have H := congrArg norm root_primitive.pow_eq_one
  rw [norm_pow,norm_one] at H
  exact (pow_left_inj₀ (norm_nonneg root) (by norm_num : (0:ℝ)≤1) (by decide : (7:ℕ)≠0)).mp
    (by simpa using H)

theorem sample_normSq (k : Sample) : Complex.normSq (sample k) = node k.1 := by
  rw [Complex.normSq_eq_norm_sq,sample,norm_mul,norm_pow,root_norm,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (node_nonneg k.1)]

theorem meanR_gram (a : α → κ → ℂ) (hn : Fintype.card α≤6) :
    meanR (fun w : κ → Sample => Complex.normSq (∏ i, ∑ j, a i j * sample (w j))) =
        (∑ e : Equiv.Perm α, ∏ i, ∑ j, a i j * (starRingEnd ℂ) (a (e i) j)).re := by
  have H := meanR_eq (fun w : κ → Sample => Complex.normSq (∏ i, ∑ j, a i j * sample (w j)))
  simp only [← Complex.mul_conj] at H
  rw [expectation_gram a hn] at H
  exact congrArg Complex.re H

theorem phase_remove (g : Fin 7 → ℝ) :
    (∑ w : Sample, (mass w.1 / 7)*g w.1) = radial g := by
  change (∑ w : Fin 7 × Fin 7, (mass w.1 / 7)*g w.1) = _
  rw [Fintype.sum_prod_type,radial]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms meanR_gram
#print axioms phase_remove
end
end OSP.MarcusFinitePositive
