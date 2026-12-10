import MarcusSphereMoment
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic
open scoped BigOperators Interval
open MeasureTheory Real
open OSP.MarcusSphereMoment

namespace OSP.MarcusCircleMoment
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def angleRoot (L : ℕ) : ℂ := circleMap 0 1 ((2*Real.pi)/(L:ℝ))

theorem angleRoot_primitive {L : ℕ} (hL : L ≠ 0) : IsPrimitiveRoot (angleRoot L) L := by
  convert Complex.isPrimitiveRoot_exp L hL using 2
  simp only [angleRoot, circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  congr 1
  ring

theorem angleRoot_pow (L t : ℕ) :
    angleRoot L ^ t = circleMap 0 1 ((t:ℝ)*((2*Real.pi)/(L:ℝ))) := by
  rw [angleRoot, circleMap_zero_pow, one_pow]

def angular (a b : α → ℂ) (x : ℝ) (z : ℂ) : ℝ :=
  Complex.normSq (∏ i, (a i*(Real.sqrt x : ℂ)*z+b i*(Real.sqrt (1-x) : ℂ)))

theorem angular_cont (a b : α → ℂ) (x : ℝ) : Continuous (angular a b x) := by
  unfold angular
  exact Complex.continuous_normSq.comp (by fun_prop)

theorem angular_rot (a b : α → ℂ) (x η : ℝ) :
    circleAverage (fun z => angular a b x (z * circleMap 0 1 η)) 0 1 =
    circleAverage (angular a b x) 0 1 := by
  rw [circleAverage_def, circleAverage_eq_integral_add (f := angular a b x) (c := 0) (R := 1) η]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change angular a b x (circleMap 0 1 θ * circleMap 0 1 η) = _
  rw [circleMap_zero_mul, one_mul]

theorem angular_eq_phaseMoment (a b : α → ℂ) (L : ℕ)
    (hL : Fintype.card α < L) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    circleAverage (angular a b x) 0 1 = phaseMoment a b L (angleRoot L) x := by
  have hp := angleRoot_primitive (L:=L) (by omega)
  let f : ℂ → ℝ := fun z => ∑ t ∈ Finset.range L, angular a b x (z * angleRoot L^t)
  have he (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) |(1:ℝ)|) :
      f z = (L:ℝ)*phaseMoment a b L (angleRoot L) x := by
    have H := phaseMoment_shift a b hp hL (z:=z) (by simpa [Metric.mem_sphere, dist_zero_right] using hz) hx
    have H' : f z / L = phaseMoment (fun i => a i*z) b L (angleRoot L) x := by
      unfold f phaseMoment angular
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      ring
    rw [H] at H'
    have hn : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    exact ((div_eq_iff hn).mp H').trans (mul_comm _ _)
  have Hconst : circleAverage f 0 1 = (L:ℝ)*phaseMoment a b L (angleRoot L) x :=
    circleAverage_const_on_circle he
  have Hsum : circleAverage f 0 1 = (L:ℝ)*circleAverage (angular a b x) 0 1 := by
    unfold f
    rw [circleAverage_fun_sum]
    · simp_rw [angleRoot_pow, angular_rot]
      simp
    · intro t ht
      apply ContinuousOn.circleIntegrable (by norm_num)
      exact ((angular_cont a b x).comp (by fun_prop)).continuousOn
  have hh := Hsum.symm.trans Hconst
  exact (mul_left_cancel₀ (by exact_mod_cast (by omega : L ≠ 0))) hh

theorem gram2_circleMoment (a b : α → ℂ) :
    (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))) =
    (((Fintype.card α+1).factorial : ℕ) : ℂ) *
      ((∫ x : ℝ in 0..1, circleAverage (angular a b x) 0 1 ∂MeasureTheory.volume : ℝ) : ℂ) := by
  let L := Fintype.card α+1
  have HH : Fintype.card α < L := Nat.lt_succ_self _
  rw [gram2_sphereMoment a b (angleRoot_primitive (L:=L) (by omega)) HH]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  apply congrArg Complex.ofReal
  apply intervalIntegral.integral_congr
  intro x hx
  exact (angular_eq_phaseMoment a b L HH
    (by simpa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx)).symm

#print axioms gram2_circleMoment
end
end OSP.MarcusCircleMoment
