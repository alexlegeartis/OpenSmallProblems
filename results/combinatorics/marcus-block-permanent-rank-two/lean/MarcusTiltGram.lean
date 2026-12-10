import MarcusTiltRadial
import Mathlib.Tactic
open scoped BigOperators Interval
open Real MeasureTheory
open OSP.MarcusCircleMoment OSP.MarcusJensen OSP.MarcusTiltRadial
namespace OSP.MarcusTiltGram
noncomputable section

theorem density_log (x : ℝ) : 2*x*Real.log (2*x) = 2*x*Real.log x + Real.log 2*(2*x) := by
  by_cases hx : x=0
  · simp [hx]
  rw [Real.log_mul (by norm_num) hx]
  ring

theorem density_log_integrable :
    IntervalIntegrable (fun x : ℝ => 2*x*Real.log (2*x)) volume 0 1 := by
  simp_rw [density_log]
  exact (weighted_log_integrable 0 1).add
    ((show Continuous (fun x : ℝ => Real.log 2*(2*x)) by fun_prop).intervalIntegrable _ _)

theorem density_log_integral :
    (∫ x in (0:ℝ)..1, 2*x*Real.log (2*x)) = Real.log 2-1/2 := by
  simp_rw [density_log]
  rw [intervalIntegral.integral_add (weighted_log_integrable 0 1)
    ((show Continuous (fun x : ℝ => Real.log 2*(2*x)) by fun_prop).intervalIntegrable _ _),
    xlog_integral 0 1 (by norm_num) (by norm_num),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id]
  norm_num [prim] <;> ring

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem gram2_tilt_first (a b : α → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    (((Fintype.card α+1).factorial : ℕ) : ℝ) *
      Real.exp ((∑ i, Complex.normSq (a i)) - (3/2)*(Fintype.card α:ℝ) -
        (Real.log 2-1/2)) ≤
      (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))).re := by
  let f : ℝ → ℝ := fun x => ∑ i, rad (Complex.normSq (b i)) x
  let g : ℝ → ℝ := fun x => circleAverage (angular a b x) 0 1
  have hg : IntervalIntegrable g volume 0 1 := by
    let poly : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (Fintype.card α+1),
      (x^k*(1-x)^(Fintype.card α-k))*Complex.normSq (OSP.MarcusCoefficients.coeff a b k)
    have hc : Continuous poly := by unfold poly; fun_prop
    apply (hc.intervalIntegrable (a:=0) (b:=1)).congr
    intro x hx
    have HH : Fintype.card α < Fintype.card α+1 := Nat.lt_succ_self _
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx'
    dsimp [g, poly]
    rw [angular_eq_phaseMoment a b _ HH hx',
      OSP.MarcusSphereMoment.phaseMoment_eq a b (angleRoot_primitive (by omega)) HH hx']
  have hb (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : Real.exp (f x) ≤ g x := by
    let u : α → ℂ := fun i => a i*(Real.sqrt x : ℂ)
    let v : α → ℂ := fun i => b i*(Real.sqrt (1-x) : ℂ)
    have hn (i : α) : u i ≠ 0 ∨ v i ≠ 0 := by
      by_contra! h
      have ha : a i=0 := (mul_eq_zero.mp h.1).resolve_right
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx.1))
      have hb : b i=0 := (mul_eq_zero.mp h.2).resolve_right
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hx.2)))
      simpa [ha,hb] using hu i
    have law (i : α) : Real.log (max (Complex.normSq (u i)) (Complex.normSq (v i))) =
        rad (Complex.normSq (b i)) x := by
      dsimp [u,v,rad]
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
        ← pow_two, ← pow_two, Real.sq_sqrt hx.1.le, Real.sq_sqrt (sub_nonneg.mpr hx.2.le)]
      rw [show Complex.normSq (a i) = 1-Complex.normSq (b i) by linarith [hu i] ]
    have J := circle_product_ge u v hn
    simp_rw [law] at J
    exact J
  have HB (i : α) : Complex.normSq (b i) ≤ 1 := by
    linarith [hu i, Complex.normSq_nonneg (a i)]
  have HF (i : α) : IntervalIntegrable (fun x => 2*x*rad (Complex.normSq (b i)) x) volume 0 1 :=
    (rad_integrable _ (Complex.normSq_nonneg _) (HB i)).continuousOn_mul
      (by fun_prop)
  have heq : (fun x => 2*x*f x) = ∑ i, (fun x => 2*x*rad (Complex.normSq (b i)) x) := by
    funext x
    simp [f,Finset.mul_sum,Finset.sum_apply]
  have hi : IntervalIntegrable (fun x => 2*x*f x) volume 0 1 := by
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => HF i)
  have hmean : (∫ x in (0:ℝ)..1, 2*x*f x) =
      (∑ i, Complex.normSq (a i)) - (3/2)*(Fintype.card α:ℝ) := by
    rw [show (fun x => 2*x*f x) = (fun x => ∑ i, 2*x*rad (Complex.normSq (b i)) x) by funext x; simp [f,Finset.mul_sum], intervalIntegral.integral_finsetSum (fun i _ => HF i)]
    have r (i : α) : (∫ x in (0:ℝ)..1, 2*x*rad (Complex.normSq (b i)) x) =
        Complex.normSq (a i)-3/2 := by
      rw [weighted_radial _ (Complex.normSq_nonneg _) (HB i)]
      linarith [hu i]
    simp_rw [r, Finset.sum_sub_distrib]
    simp [mul_comm]
  let F : ℝ → ℝ := fun x => f x-Real.log (2*x)
  have he : (fun x => 2*x*F x) = (fun x => 2*x*f x-2*x*Real.log (2*x)) := by
    funext x
    simp [F, mul_sub]
  have J := weighted_jensen F g (by rw [he]; exact hi.sub density_log_integrable) hg
    (fun x hx => by
      have hp : 0 < 2*x := by linarith [hx.1]
      dsimp [F]
      rw [Real.exp_sub,Real.exp_log hp]
      convert hb x hx using 1
      field_simp [hx.1.ne'])
  rw [he, intervalIntegral.integral_sub hi density_log_integrable, hmean,density_log_integral] at J
  rw [gram2_circleMoment a b]
  simpa [Complex.mul_re] using mul_le_mul_of_nonneg_left J
    (by positivity : 0 ≤ (((Fintype.card α+1).factorial : ℕ) : ℝ))

#print axioms gram2_tilt_first
end
end OSP.MarcusTiltGram
