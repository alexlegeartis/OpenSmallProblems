import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OSP.CSS
open scoped BigOperators
open Finset

noncomputable def jump (a : ℝ) (A k : ℕ) : ℝ := ((k:ℝ)+1-a)/A

theorem jump_pos {a : ℝ} (ha : a<1) {A : ℕ} (hA : 0<A) (k : ℕ) : 0<jump a A k := by
  have hn : (0:ℝ)≤k := Nat.cast_nonneg k
  exact div_pos (by linarith) (by exact_mod_cast hA)

theorem fract_at_own_jump (a : ℝ) {A : ℕ} (hA : 0<A) (k : ℕ) :
    Int.fract (a+(A:ℝ)*jump a A k)=0 := by
  have h : (A:ℝ)≠0 := by exact_mod_cast hA.ne'
  have e : a+(A:ℝ)*jump a A k=((k:ℕ):ℝ)+1 := by unfold jump; field_simp; ring
  rw [e]
  exact_mod_cast (Int.fract_intCast (R:=ℝ) ((k:ℤ)+1))

theorem orderedJumps_card_le_floor (b t : ℝ) (B : ℕ) (hb : 0≤b) (ht : 0≤t) (hB : 0<B) :
    (((range B).filter fun l=>jump b B l≤t).card:ℤ)≤⌊b+(B:ℝ)*t⌋ := by
  have hp : 0<(B:ℝ) := by exact_mod_cast hB
  have hq : 0≤⌊b+(B:ℝ)*t⌋ := Int.floor_nonneg.mpr (add_nonneg hb (mul_nonneg hp.le ht))
  let q := (⌊b+(B:ℝ)*t⌋:ℤ).toNat
  have he : (q:ℤ)=⌊b+(B:ℝ)*t⌋ := Int.toNat_of_nonneg hq
  rw [←he]
  have hc := card_le_card (t:=range q) (s:=(range B).filter fun l=>jump b B l≤t) (by
    intro l hl
    have H := (Finset.mem_filter.mp hl).2
    have E : ((l:ℤ)+1:ℝ)≤b+(B:ℝ)*t := by
      have hh := (div_le_iff₀ hp).mp H
      push_cast
      linarith [hh]
    have H' : (l:ℤ)+1≤⌊b+(B:ℝ)*t⌋ := (Int.le_floor).mpr (by push_cast; exact E)
    rw [←he] at H'
    exact Finset.mem_range.mpr (by omega))
  rw [card_range] at hc
  exact_mod_cast hc

theorem cross_floor_sum (a b : ℝ) (A B : ℕ) (ha : 0≤a) (ha' : a<1)
    (hb : 0≤b) (hb' : b<1) (hA : 0<A) (hB : 0<B) :
    (A:ℤ)*B ≤
      (∑ k∈range A, ⌊b+(B:ℝ)*jump a A k⌋) +
      (∑ l∈range B, ⌊a+(A:ℝ)*jump b B l⌋) := by
  have lower (a b : ℝ) (A B : ℕ) (ha : a<1) (hb : 0≤b) (hA : 0<A) (hB : 0<B) :
      (∑ k∈range A, ∑ l∈range B, if jump b B l≤jump a A k then (1:ℤ) else 0) ≤
      (∑ k∈range A, ⌊b+(B:ℝ)*jump a A k⌋) := by
    apply Finset.sum_le_sum
    intro k _
    simpa only [← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one] using
      orderedJumps_card_le_floor b (jump a A k) B hb (jump_pos ha hA k).le hB
  calc
    (A:ℤ)*B = ∑ k∈range A,∑ l∈range B,(1:ℤ) := by simp
    _ ≤ ∑ k∈range A,∑ l∈range B,
        ((if jump b B l≤jump a A k then (1:ℤ) else 0) +
        (if jump a A k≤jump b B l then (1:ℤ) else 0)) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      rcases le_total (jump b B l) (jump a A k) with h|h <;> simp [h] <;> split <;> norm_num
    _ = (∑ k∈range A,∑ l∈range B,if jump b B l≤jump a A k then (1:ℤ) else 0)+
        (∑ l∈range B,∑ k∈range A,if jump a A k≤jump b B l then (1:ℤ) else 0) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ _ := add_le_add (lower a b A B ha' hb hA hB) (lower b a B A hb' ha hB hA)

#print axioms cross_floor_sum
end OSP.CSS
