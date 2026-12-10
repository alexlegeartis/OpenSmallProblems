import MarcusLogMean
import Mathlib.Tactic
open scoped BigOperators Interval
open Filter MeasureTheory Metric Real
open OSP.MarcusCircleMoment OSP.MarcusLogMean

namespace OSP.MarcusJensen
noncomputable section

theorem exp_tangent (a x : ℝ) : Real.exp a * (x+(1-a)) ≤ Real.exp x := by
  calc
    _ = Real.exp a * ((x-a)+1) := by ring
    _ ≤ Real.exp a * Real.exp (x-a) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
    _ = Real.exp x := by rw [← Real.exp_add]; congr 1; ring

theorem circle_exp_jensen (f : ℂ → ℝ)
    (hf : CircleIntegrable f 0 1) (he : CircleIntegrable (fun z => Real.exp (f z)) 0 1) :
    Real.exp (circleAverage f 0 1) ≤ circleAverage (fun z => Real.exp (f z)) 0 1 := by
  let a := circleAverage f 0 1
  let g : ℂ → ℝ := fun z => Real.exp a • (f z + (1-a))
  have hg : CircleIntegrable g 0 1 := by
    rw [circleIntegrable_def]
    exact (hf.add (circleIntegrable_const (1-a) 0 1)).smul (Real.exp a)
  have M := circleAverage_mono hg he (fun z _ => exp_tangent a (f z))
  have E : circleAverage g 0 1 = Real.exp a := by
    unfold g
    rw [circleAverage_fun_smul, circleAverage_fun_add hf (circleIntegrable_const _ 0 1),
      circleAverage_const]
    change Real.exp a * (a+(1-a)) = _
    ring
  simpa only [E] using M

variable {α : Type*} [Fintype α] [DecidableEq α]

def logsum (a b : α → ℂ) (z : ℂ) : ℝ :=
  ∑ i, Real.log (Complex.normSq (a i*z+b i))

theorem log_term_integrable (a b : ℂ) :
    CircleIntegrable (fun z => Real.log (Complex.normSq (a*z+b))) 0 1 := by
  rw [circleIntegrable_def]
  simp only [Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
  change IntervalIntegrable ((2:ℝ) • (fun θ : ℝ => Real.log ‖a*circleMap 0 1 θ+b‖)) volume 0 (2*Real.pi)
  exact
    (MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ => a*z+b)
      (c := 0) (R := 1) (fun _ _ => by fun_prop)).smul (2:ℝ)

theorem circle_product_ge (a b : α → ℂ) (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    Real.exp (∑ i, Real.log (max (Complex.normSq (a i)) (Complex.normSq (b i)))) ≤
    circleAverage (fun z => Complex.normSq (∏ i, (a i*z+b i))) 0 1 := by
  classical
  let roots : Finset ℂ := Finset.univ.image (fun i : α => -(b i/a i))
  have H : (fun z => Real.exp (logsum a b z)) =ᶠ[codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|)]
      (fun z => Complex.normSq (∏ i, (a i*z+b i))) := by
    have once : {z : ℂ | z ∉ roots} ∈ codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|) := by
      apply codiscreteWithin_iff_locallyFiniteComplementWithin.2
      intro z hz
      use Set.univ
      simp only [univ_mem, Set.univ_inter, true_and]
      apply roots.finite_toSet.subset
      intro y hy
      simpa using hy.2
    filter_upwards [once] with z hz
    have nz (i : α) : a i*z+b i ≠ 0 := by
      intro h
      by_cases ha : a i=0
      · exact ((hn i).resolve_left (not_not_intro ha)) (by simpa [ha] using h)
      · have hh : z = -(b i/a i) := by
          rw [← neg_div]
          apply (eq_div_iff ha).2
          linear_combination h 
        exact hz (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hh.symm⟩)
    simp only [logsum, Real.exp_sum, map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact Real.exp_log (Complex.normSq_pos.mpr (nz i))
  have hc : CircleIntegrable (fun z => Complex.normSq (∏ i, (a i*z+b i))) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    exact (Complex.continuous_normSq.comp (by fun_prop)).continuousOn
  have hf : CircleIntegrable (logsum a b) 0 1 := by
    rw [circleIntegrable_def]
    rw [show (fun θ : ℝ => logsum a b (circleMap 0 1 θ)) =
      ∑ i, (fun θ : ℝ => Real.log (Complex.normSq (a i * circleMap 0 1 θ + b i))) by
        funext θ
        simp [logsum, Finset.sum_apply] ]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => log_term_integrable (a i) (b i))
  have E : circleAverage (logsum a b) 0 1 =
      ∑ i, Real.log (max (Complex.normSq (a i)) (Complex.normSq (b i))) := by
    unfold logsum
    rw [circleAverage_fun_sum (fun i _ => log_term_integrable (a i) (b i))]
    simp_rw [log_normSq_circleAverage]
  have J := circle_exp_jensen (logsum a b) hf (hc.congr_codiscreteWithin H.symm)
  rw [E, circleAverage_congr_codiscreteWithin H (by norm_num)] at J
  exact J

theorem exp_integral_unit_le (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ x ∈ Set.Ioo (0:ℝ) 1, Real.exp (f x) ≤ g x) :
    Real.exp (∫ x in (0:ℝ)..1, f x) ≤ ∫ x in (0:ℝ)..1, g x := by
  let m := ∫ x in (0:ℝ)..1, f x
  let l := fun x => Real.exp m * (f x + (1-m))
  have hl : IntervalIntegrable l volume 0 1 :=
    (hf.add (intervalIntegrable_const (c:=1-m))).const_mul _
  have E : (∫ x in (0:ℝ)..1, l x) = Real.exp m := by
    unfold l
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hf intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    change Real.exp m * (m+(1-m)) = _
    ring
  have K := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 1) hl hg
    (fun x hx => (exp_tangent m (f x)).trans (h x hx))
  simpa only [E] using K

def rad (s x : ℝ) : ℝ := Real.log (max ((1-s)*x) (s*(1-x)))

theorem rad_integrable (s : ℝ) (hs : 0 ≤ s) (h1 : s ≤ 1) :
    IntervalIntegrable (rad s) volume 0 1 := by
  rcases hs.eq_or_lt with h0 | h0
  · subst s
    apply (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).congr
    intro x hx
    have H := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at H
    simp [rad,max_eq_left H.1]
  rcases h1.eq_or_lt with h1 | h1
  · subst s
    have H : IntervalIntegrable (fun x : ℝ => Real.log (1-x)) volume 0 1 := by
      simpa using (intervalIntegral.intervalIntegrable_log' (a:=1) (b:=0)).comp_sub_left 1
    apply H.congr
    intro x hx
    have U := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at U
    simp [rad,max_eq_right (sub_nonneg.mpr U.2)]
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold rad
  apply ContinuousOn.log (by fun_prop)
  intro x hx
  by_cases hx0 : x=0
  · subst x
    simpa using h0
  · apply ne_of_gt
    exact (mul_pos (sub_pos.mpr h1) (lt_of_le_of_ne hx.1 (Ne.symm hx0))).trans_le (le_max_left _ _)

theorem gram2_jensen_unit (a b : α → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    (((Fintype.card α+1).factorial : ℕ) : ℝ) * Real.exp (-(Fintype.card α:ℝ)) ≤
      (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))).re := by
  let f : ℝ → ℝ := fun x => ∑ i, rad (Complex.normSq (b i)) x
  let g : ℝ → ℝ := fun x => circleAverage (angular a b x) 0 1
  have HB (i : α) : Complex.normSq (b i) ≤ 1 := by linarith [hu i, Complex.normSq_nonneg (a i)]
  have HF (i : α) : IntervalIntegrable (rad (Complex.normSq (b i))) volume 0 1 :=
    rad_integrable _ (Complex.normSq_nonneg _) (HB i)
  have hf : IntervalIntegrable f volume 0 1 := by
    rw [show f = ∑ i, rad (Complex.normSq (b i)) by
      funext x
      simp [f, Finset.sum_apply] ]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => HF i)
  have hm : (∫ x in (0:ℝ)..1, f x) = -(Fintype.card α:ℝ) := by
    unfold f
    rw [intervalIntegral.integral_finsetSum]
    · have R (i : α) : (∫ x in (0:ℝ)..1, rad (Complex.normSq (b i)) x) = -1 :=
        radial_log_unit_closed _ (Complex.normSq_nonneg _) (HB i)
      simp_rw [R]
      simp
    · exact fun i _ => HF i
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
  have J := exp_integral_unit_le f g hf hg hb
  rw [hm] at J
  rw [gram2_circleMoment a b]
  simpa [Complex.mul_re] using mul_le_mul_of_nonneg_left J
    (by positivity : 0 ≤ (((Fintype.card α+1).factorial : ℕ) : ℝ))

#print axioms gram2_jensen_unit
#print axioms circle_exp_jensen
#print axioms circle_product_ge
end
end OSP.MarcusJensen
