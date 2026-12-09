import Green25Finite
import Mathlib.Data.Nat.Choose.Bounds

open scoped BigOperators
namespace OSP.Green25

theorem binomial_palette_bound (d t : ℕ) (hd : 0<d) :
    1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j ≤ (t+1)*d^t := by
  let J := (Finset.range (t+1)).filter (fun j => 0<j)
  have hJ : insert 0 J = Finset.range (t+1) := by
    ext x
    simp [J,Finset.mem_insert,Finset.mem_filter]
    omega
  have h0 : 0 ∉ J := by simp [J]
  calc
    _ = ∑ j ∈ Finset.range (t+1), d.choose j := by
      change 1 + ∑ j ∈ J, d.choose j = _
      rw [← hJ,Finset.sum_insert h0,Nat.choose_zero_right]
    _ ≤ ∑ _j ∈ Finset.range (t+1), d^t := by
      refine Finset.sum_le_sum (fun j hj => (Nat.choose_le_pow d j).trans ?_)
      exact Nat.pow_le_pow_right hd (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp

theorem sqrt_fourth_balances (d u : ℝ) (hd : 0<d) (hu : 0≤u) :
    Real.sqrt (Real.sqrt (u/d)) ^ 2 * d = Real.sqrt (d*u) := by
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hh : Real.sqrt (u/d)*d = Real.sqrt ((u/d)*d^2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
  rw [hh]
  congr 1
  field_simp

theorem density_parameter_bound (m : ℕ) (u v : ℝ)
    (hu : Real.log (4*(m:ℝ)) ≤ u) (hv : u ≤ v) (h0 : 0≤u) (hm : 0<m) :
    ((m-1:ℕ):ℝ)*(Real.exp (-8*u)+Real.exp (-v)) ≤ 1/2 := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have h4 : (0:ℝ)<4*(m:ℝ) := by positivity
  have he : Real.exp (-u) ≤ (4*(m:ℝ))⁻¹ := by
    rw [← Real.exp_log h4,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 : Real.exp (-8*u) ≤ (4*(m:ℝ))⁻¹ := (Real.exp_le_exp.mpr (by linarith)).trans he
  have h2 : Real.exp (-v) ≤ (4*(m:ℝ))⁻¹ := (Real.exp_le_exp.mpr (by linarith)).trans he
  have h3 : ((m-1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le m 1
  calc
    _ ≤ (m:ℝ)*((4*(m:ℝ))⁻¹+(4*(m:ℝ))⁻¹) :=
      mul_le_mul h3 (add_le_add h1 h2) (by positivity) hm'.le
    _ = _ := by field_simp; ring

theorem output_parameter_bound (N M L m : ℝ) (u v : ℝ)
    (_hN : 0≤N) (hM : 0≤M) (hMN : M≤2*N)
    (hL : 0<L) (hm : 0<m) (hu : 0≤u)
    (hv : v+Real.log (400*L*m)≤u) :
    2*L*m*M*Real.exp (-8*u) ≤ (N/100)*Real.exp (-v) := by
  have hp : 0<400*L*m := by positivity
  have h1 : Real.exp (-8*u) ≤ Real.exp (-v) / (400*L*m) := by
    rw [←Real.exp_log hp,div_eq_mul_inv,←Real.exp_neg,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 2*L*m*M*(Real.exp (-v)/(400*L*m)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (M/200)*Real.exp (-v) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

#print axioms binomial_palette_bound
#print axioms sqrt_fourth_balances
#print axioms density_parameter_bound
#print axioms output_parameter_bound
end OSP.Green25
