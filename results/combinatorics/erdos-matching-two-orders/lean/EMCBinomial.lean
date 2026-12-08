import EMCThreshold
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
namespace OSP.EMC

lemma choose_bound_real {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((r*s+s-2).choose (r-1) : ℝ) ≤
      (1 + 1/(r:ℝ))^(r-1) * (((r*s-1).choose (r-1) : ℕ) : ℝ) := by
  let a := r*s-1
  let b := r*s+s-2
  let k := r-1
  let c := 1+1/(r:ℝ)
  change (b.choose k : ℝ) ≤ c^k*(a.choose k : ℝ)
  have hs1 : r ≤ r*s := by nlinarith
  have hsb : b=a+(s-1) := by dsimp [a,b]; omega
  have hfact (i : ℕ) (hi : i∈range k) :
      ((b-i : ℕ) : ℝ) ≤ c * ((a-i : ℕ) : ℝ) := by
    have hi' : i < k := mem_range.mp hi
    have hiA : i ≤ a := by dsimp [a,k] at *; omega
    have hiB : i ≤ b := by omega
    have rpos : 0 < (r:ℝ) := by positivity
    have hA : (a:ℝ) = (r:ℝ)*(s:ℝ)-1 := by
      dsimp [a]
      rw [Nat.cast_sub (by omega : 1≤r*s)]
      push_cast
      ring
    have hB : (b:ℝ) = (a:ℝ)+(s:ℝ)-1 := by
      rw [hsb,Nat.cast_add,Nat.cast_sub (by omega : 1≤s),Nat.cast_one]
      ring
    have hin : (i:ℝ)+1 ≤ r := by exact_mod_cast (show i+1≤r from by dsimp [k] at hi'; omega)
    rw [Nat.cast_sub hiA,Nat.cast_sub hiB]
    dsimp [c]
    field_simp
    nlinarith
  have hpro := Finset.prod_le_prod (s:=range k)
    (f:=fun i => ((b-i : ℕ) : ℝ)) (g:=fun i => c*((a-i : ℕ) : ℝ))
    (fun i _ => by positivity) hfact
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,← Nat.cast_prod,← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range,← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at hpro
  push_cast at hpro
  have hp : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply (le_of_mul_le_mul_left ?_ hp)
  convert hpro using 1 <;> ring

lemma factor_lt_half {r : ℕ} (hr : 4 ≤ r) :
    2 * (1 + 1/(r:ℝ))^(r-1) < r := by
  rcases (show r=4 ∨ r=5 ∨ 6≤r from by omega) with rfl | rfl | hh
  · norm_num
  · norm_num
  have rpos : 0<(r:ℝ) := by positivity
  have hp : 0≤1+1/(r:ℝ) := by positivity
  have hle : (1 + 1/(r:ℝ)) ^ (r-1) ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp (1/(r:ℝ))^(r-1) := by
        exact pow_le_pow_left₀ hp (by simpa [add_comm] using Real.add_one_le_exp (1/(r:ℝ))) _
      _ = Real.exp ((↑(r-1):ℝ)*(1/(r:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
        field_simp
        linarith
  have hr6 : (6:ℝ) ≤ r := by exact_mod_cast hh
  linarith [Real.exp_one_lt_three]

lemma twice_neighbor_choose {r s : ℕ} (hr : 4 ≤ r) (hs : 2 ≤ s) :
    2*(r*s+s-2).choose (r-1) < r*(r*s-1).choose (r-1) := by
  have h := choose_bound_real (show 2≤r by omega) hs
  have g := factor_lt_half hr
  have hpos : (0:ℝ) < ((r*s-1).choose (r-1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (show r-1≤r*s-1 by
      have : r≤r*s := by nlinarith
      omega)
  exact_mod_cast (show 2*((r*s+s-2).choose (r-1):ℝ) < (r:ℝ)*((r*s-1).choose (r-1):ℝ) by
    nlinarith [mul_pos (show 0<(r:ℝ)-2*(1+1/(r:ℝ))^(r-1) by linarith) hpos])

#print axioms twice_neighbor_choose
end OSP.EMC
