import Green25Rounding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics
open scoped Topology

namespace OSP.Green25

theorem asymptotic_fifth_base (β C : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1) (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, C * (b^β + Real.log b) * Real.log b ^ (4:ℕ) ≤ b := by
  let e := (1-β)/10
  have he : 0<e := by dsimp [e]; linarith
  have heq : 5*e+β < 1 := by dsimp [e]; linarith
  have ha := (isLittleO_log_rpow_atTop he).def (c:=1) one_pos
  have hb := (tendsto_rpow_atTop (show 0 < 1-(5*e+β) by linarith)).eventually_ge_atTop (2*C)
  filter_upwards [ha,hb,eventually_ge_atTop (1:ℝ)] with b hlog hB hbase
  have b0 : 0<b := by linarith
  have hnon : 0 ≤ Real.log b := Real.log_nonneg hbase
  have hp : 0 ≤ b^e := by positivity
  have hlog' : Real.log b ≤ b^e := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hnon,abs_of_nonneg hp] using hlog
  have hs1 : b^β ≤ b^(e+β) := Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hs2 : b^e ≤ b^(e+β) := Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hprod : b^(e+β) * (b^e)^4 = b^(5*e+β) := by
    rw [← Real.rpow_natCast (b^e), ← Real.rpow_mul b0.le, ← Real.rpow_add b0]
    push_cast
    congr 1 <;> ring
  calc
    C*(b^β+Real.log b)*Real.log b^4 ≤ C*(2*b^(e+β))*(b^e)^4 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      · exact pow_le_pow_left₀ hnon hlog' _
      · positivity
      · positivity
    _ = (2*C)*b^(5*e+β) := by rw [← hprod]; ring
    _ ≤ b^(1-(5*e+β))*b^(5*e+β) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = b := by rw [← Real.rpow_add b0,show 1-(5*e+β)+(5*e+β)=1 by ring,Real.rpow_one]

#print axioms asymptotic_fifth_base
end OSP.Green25
