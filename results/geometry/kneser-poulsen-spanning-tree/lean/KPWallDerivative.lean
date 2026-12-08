import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace OSP.KP
open Real Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def wallScalar (w b : X → ℝ) (s : ℝ) :=
  ∫ x, 2*w x * √(max 0 (s+b x)) ∂μ

def powerIntegral (w b : X → ℝ) (r s : ℝ) :=
  ∫ x, w x * ((s+b x)^r) ∂μ

lemma hasDerivAt_powerIntegral (w b : X → ℝ) (hw : Measurable w) (hb : Measurable b)
    (M B r s : ℝ) (hB : ∀ x, |w x|≤B) (hM : ∀ x, |b x|≤M)
    (hr : r≤1) (hs : M+1<s) :
    HasDerivAt (powerIntegral (μ:=μ) w b r) (r*powerIntegral (μ:=μ) w b (r-1) s) s := by
  let f (s : ℝ) (x : X) := w x * (s+b x)^r
  let g (s : ℝ) (x : X) := r*(w x*(s+b x)^(r-1))
  let U := Ioi (M+1)
  have hf (s : ℝ) : Measurable (f s) := hw.mul ((measurable_const.add hb).pow_const _)
  have hg (s : ℝ) : Measurable (g s) := measurable_const.mul (hw.mul ((measurable_const.add hb).pow_const _))
  have hbase (s' : ℝ) (hs' : s'∈U) (x : X) : 1≤s'+b x := by
    have hxx := (abs_le.mp (hM x)).1
    change M+1<s' at hs'
    linarith
  have hi : Integrable (f s) μ := by
    apply Integrable.of_bound (C:=B*(s+M)) (hf s).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    have h₀ := hbase s hs x
    have hu : s+b x≤s+M := by linarith [(abs_le.mp (hM x)).2]
    have hp : (s+b x)^r≤s+M :=
      (rpow_le_rpow_of_exponent_le h₀ hr).trans (by simpa using hu)
    have hp₀ : 0 ≤ (s+b x)^r := rpow_nonneg (by linarith) _
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp₀]
    exact mul_le_mul (hB x) hp hp₀ ((abs_nonneg _).trans (hB x))
  have hd :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=f) (F':=g)
      (bound := fun _ : X => |r| * B) (Ioi_mem_nhds hs)
      (Eventually.of_forall (fun t => (hf t).aestronglyMeasurable)) hi (hg s).aestronglyMeasurable
      (Eventually.of_forall (by
        intro x t ht
        have h₀ := hbase t ht x
        have h₁ : (t+b x)^(r-1)≤1 := rpow_le_one_of_one_le_of_nonpos h₀ (by linarith)
        have hp₀ : 0 ≤ (t+b x)^(r-1) := rpow_nonneg (by linarith) _
        simp only [g,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp₀]
        gcongr
        calc
          _ ≤ |w x| * 1 := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
          _ ≤ _ := by simpa using hB x))
      (integrable_const _)
      (Eventually.of_forall (by
        intro x t ht
        have h₀ : t+b x≠0 := by linarith [hbase t ht x]
        have hp := (Real.hasDerivAt_rpow_const (x:=t+b x) (p:=r) (Or.inl h₀)).comp t
          ((hasDerivAt_id t).add_const (b x))
        have hq := hp.const_mul (w x)
        have he : w x * (r*(t+b x)^(r-1)*1)=g t x := by simp [g]; ring
        rw [he] at hq
        exact hq))).2
  have eq : (∫ x, g s x ∂μ) = r*powerIntegral (μ:=μ) w b (r-1) s := by
    simp only [g,powerIntegral,integral_const_mul]
  rw [eq] at hd
  exact hd

theorem wallScalar_second_neg (w b : X → ℝ) (hw : Measurable w) (hb : Measurable b)
    (M B : ℝ) (hB : ∀ x, |w x|≤B) (hM : ∀ x, |b x|≤M)
    (hw₀ : ∀ x, 0≤w x) (hwpos : 0<μ {x | 0<w x}) {s : ℝ} (hs : M+1<s) :
    deriv (deriv (wallScalar (μ:=μ) w b)) s < 0 := by
  have hFirst {t : ℝ} (ht : M+1<t) :
      deriv (wallScalar (μ:=μ) w b) t = powerIntegral (μ:=μ) w b (-1/2) t := by
    have H := (hasDerivAt_powerIntegral (μ:=μ) w b hw hb M B (1/2) t hB hM (by norm_num) ht).const_mul 2
    have hd : HasDerivAt (fun u => 2*powerIntegral (μ:=μ) w b (1/2) u)
        (powerIntegral (μ:=μ) w b (-1/2) t) t := by
      have he : (1:ℝ)/2-1= -1/2 := by norm_num
      rw [he] at H
      have e : 2*((1/2:ℝ)*powerIntegral (μ:=μ) w b (-1/2) t)=powerIntegral (μ:=μ) w b (-1/2) t := by ring
      rw [e] at H
      exact H
    have heq : (fun u => 2*powerIntegral (μ:=μ) w b (1/2) u) =ᶠ[𝓝 t] wallScalar (μ:=μ) w b := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      unfold powerIntegral wallScalar
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change M+1<u at hu
      have hn : 0≤u+b x := by linarith [(abs_le.mp (hM x)).1]
      change 2*(w x*(u+b x)^(1/2:ℝ))=2*w x*√(max 0 (u+b x))
      rw [max_eq_right hn,sqrt_eq_rpow]
      ring
    exact (hd.congr_of_eventuallyEq heq.symm).deriv
  have hS := hasDerivAt_powerIntegral (μ:=μ) w b hw hb M B (-1/2) s hB hM (by norm_num) hs
  have hEq : powerIntegral (μ:=μ) w b (-1/2) =ᶠ[𝓝 s] deriv (wallScalar (μ:=μ) w b) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (hFirst ht).symm
  rw [(hS.congr_of_eventuallyEq hEq.symm).deriv]
  apply mul_neg_of_neg_of_pos (by norm_num)
  let f (x : X) := w x * (s+b x)^((-1/2:ℝ)-1)
  change 0<∫ x, f x ∂μ
  have hbase (x : X) : 1≤s+b x := by linarith [(abs_le.mp (hM x)).1]
  have hf (x : X) : 0<(s+b x)^((-1/2:ℝ)-1) := rpow_pos_of_pos (by linarith [hbase x]) _
  have hF : Integrable f μ := by
    have hm : Measurable f := hw.mul ((measurable_const.add hb).pow_const _)
    apply Integrable.of_bound (C:=B) hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    have h₁ : (s+b x)^((-1/2:ℝ)-1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (hbase x) (by norm_num)
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf x).le]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans (by simpa using hB x)
  apply (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hw₀ x) (hf x).le) hF).mpr
  exact hwpos.trans_le (measure_mono (fun x hx => (mul_pos hx (hf x)).ne'))

#print axioms wallScalar_second_neg
end
end OSP.KP
