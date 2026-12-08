import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace OSP.NayarFull
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

def rho (p u : ℝ) : ℝ := p * Real.exp (p*u - Real.exp (p*u))

theorem rho_pos {p : ℝ} (hp : 0 < p) (u : ℝ) : 0 < rho p u :=
  mul_pos hp (Real.exp_pos _)

theorem hasDerivAt_negSurvival (p u : ℝ) :
    HasDerivAt (fun x => -Real.exp (-Real.exp (p*x))) (rho p u) u := by
  have h0 : HasDerivAt (fun x : ℝ => p*x) p u := by simpa using (hasDerivAt_id u).const_mul p
  have h : -(Real.exp (-Real.exp (p*u)) * -(Real.exp (p*u) * p)) = rho p u := by
    unfold rho
    rw [Real.exp_neg, Real.exp_sub]
    ring
  simpa only [Pi.neg_apply, h] using! h0.exp.neg.exp.neg

theorem negSurvival_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => -Real.exp (-Real.exp (p*x))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => p*x) atTop atTop :=
    Tendsto.const_mul_atTop hp tendsto_id
  have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h0))
  simpa using h1.neg

theorem rho_tail_real {p : ℝ} (hp : 0 < p) (a : ℝ) :
   (∫ u in Ioi a, rho p u) = Real.exp (-Real.exp (p*a)) := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun u _ => hasDerivAt_negSurvival p u) (fun u _ => (rho_pos hp u).le)
    (negSurvival_atTop hp) (a := a)

theorem rho_tail {p : ℝ} (hp : 0 < p) (a : ℝ) :
    (∫⁻ u in Ici a, ENNReal.ofReal (rho p u)) =
      ENNReal.ofReal (Real.exp (-Real.exp (p*a))) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg'
        (fun u _ => hasDerivAt_negSurvival p u) (fun u _ => (rho_pos hp u).le)
        (negSurvival_atTop hp))
      (Filter.Eventually.of_forall fun u => (rho_pos hp u).le),
    rho_tail_real hp]

theorem rho_mass {p : ℝ} (hp : 0 < p) :
    (∫⁻ u, ENNReal.ofReal (rho p u)) = 1 := by
  let S : ℕ → Set ℝ := fun k => Ici (-(k:ℝ))
  have hs : (⋃ k, S k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k,hk⟩ := exists_nat_ge (-x)
    exact ⟨k, by change -(k:ℝ) ≤ x; linarith⟩
  have hd : Directed (· ⊆ ·) S := by
    apply Monotone.directed_le
    intro i j hij u hu
    change -(j:ℝ) ≤ u
    exact le_trans (neg_le_neg (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij)) hu
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hs,
    setLIntegral_iUnion_of_directed _ hd]
  simp only [S, rho_tail hp]
  apply le_antisymm
  · exact iSup_le fun k => ENNReal.ofReal_le_one.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le))
  · have harg : Tendsto (fun k : ℕ => p * -(k:ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_pos hp).2 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hinner := Real.tendsto_exp_atBot.comp harg
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hinner.neg
    have hresult : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (-Real.exp (p * -(k:ℝ)))))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
    exact le_of_tendsto' hresult fun k => le_iSup
      (fun k : ℕ => ENNReal.ofReal (Real.exp (-Real.exp (p * -(k:ℝ))))) k

theorem rho_threshold {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ u in {u | r ≤ Real.exp u}, ENNReal.ofReal (rho p u)) =
      ENNReal.ofReal (Real.exp (-(r^p))) := by
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    simpa [Real.zero_rpow hp.ne', (Real.exp_pos _).le] using rho_mass hp
  · have hs : {u : ℝ | r ≤ Real.exp u} = Ici (Real.log r) := by
      ext u
      exact (Real.log_le_iff_le_exp h).symm
    rw [hs, rho_tail hp, Real.rpow_def_of_pos h, mul_comm p (Real.log r)]

#print axioms rho_threshold
end
end OSP.NayarFull
