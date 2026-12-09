import Green25AsymptoticBase
import Mathlib.Data.Nat.Log

open Filter
open scoped Topology
namespace OSP.Green25

theorem binary_scale_integer (N m : ℕ) (hN : 1<N) :
    let b := Nat.clog 2 N
    let H := 2^(b%m)
    let M := H*(2^m)^(b/m)
    M = 2^b ∧ N ≤ M ∧ M ≤ 2*N ∧ M < 2^(b+1) := by
  dsimp only
  let b := Nat.clog 2 N
  change 2^(b%m)*(2^m)^(b/m) = 2^b ∧ _ ∧ _ ∧ _
  have hM : 2^(b%m)*(2^m)^(b/m) = 2^b := by
    rw [← pow_mul,← pow_add,add_comm,Nat.div_add_mod]
  have hb : 0<b := Nat.clog_pos (by decide) hN
  have hmid : 2^(b-1) < N := Nat.pow_pred_clog_lt_self (by decide : 1<(2:ℕ)) hN
  have hprev : b = (b-1)+1 := by omega
  have hmul : 2^b ≤ 2*N := by
    conv_lhs => rw [hprev,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ hmid.le
  rw [hM]
  refine ⟨rfl,Nat.le_pow_clog (by decide) _,hmul,?_⟩
  change (2:ℕ)^b < 2^(b+1)
  rw [pow_succ]
  have hp : 0<(2:ℕ)^b := by positivity
  omega

theorem binary_scale_logs (N : ℕ) (hN : 1<N) :
    let b := Nat.clog 2 N
    Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2 ∧
    (b:ℝ) ≤ 1 + Real.log (N:ℝ)/Real.log 2 := by
  dsimp only
  let b := Nat.clog 2 N
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hb : 0<b := Nat.clog_pos (by decide) hN
  have hle : (N:ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<(2:ℕ)) N
  have hlt : (2:ℝ)^(b-1:ℕ) < (N:ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1<(2:ℕ)) hN
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log hNp hle
  have hl' := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow] at hl hl'
  have hs : ((b-1:ℕ):ℝ) = (b:ℝ)-1 := by exact_mod_cast Nat.cast_sub hb
  rw [hs] at hl'
  exact ⟨hl,by have ht := (le_div_iff₀ hpos).2 hl'.le; linarith⟩

theorem binary_scale_tendsto : Tendsto (fun N : ℕ => (Nat.clog 2 N:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  let k := ⌈C⌉₊+1
  filter_upwards [eventually_ge_atTop (2^k)] with N hN
  have hk : k≤Nat.clog 2 N := by
    simpa [Nat.clog_pow 2 k (by decide)] using Nat.clog_mono_right 2 hN
  have hc : C ≤ (k:ℝ) := (Nat.le_ceil C).trans (by dsimp [k]; push_cast; linarith)
  exact hc.trans (by exact_mod_cast hk)

#print axioms binary_scale_integer
#print axioms binary_scale_logs
#print axioms binary_scale_tendsto
end OSP.Green25
