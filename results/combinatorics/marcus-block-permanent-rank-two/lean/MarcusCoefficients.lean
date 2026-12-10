import MarcusMoments
import Mathlib.Data.Complex.Basic

open scoped BigOperators

namespace OSP.MarcusCoefficients
open OSP.MarcusMoments
noncomputable section

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

def weight (k : ℕ) : ℕ := k.factorial * (Fintype.card α-k).factorial

def coeff (a b : α → R) (k : ℕ) : R :=
  ∑ s : Finset α with s.card=k, switchedProd a b s

theorem group_one (a b c d : α → R) (s : Finset α) :
    (∑ t : Finset α, (if s.card=t.card then weight (α:=α) s.card else 0) •
      (switchedProd a b s * switchedProd c d t))
      = weight (α:=α) s.card • (switchedProd a b s * coeff c d s.card) := by
  classical
  unfold coeff
  rw [Finset.mul_sum, Finset.smul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : s.card=t.card <;> simp [h,eq_comm]

theorem permanent_coefficients (a b c d : α → R) :
    (∑ e : Equiv.Perm α, ∏ i, (a i*c (e i)+b i*d (e i))) =
      ∑ k ∈ Finset.range (Fintype.card α+1),
        weight (α:=α) k • (coeff a b k * coeff c d k) := by
  classical
  rw [permanent_rank_two_expansion]
  change (∑ s : Finset α, ∑ t : Finset α,
      (if s.card=t.card then weight (α:=α) s.card else 0) •
        (switchedProd a b s * switchedProd c d t)) = _
  simp_rw [group_one]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset α))) (t := Finset.range (Fintype.card α+1))
    (g := fun s : Finset α => s.card)
    (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  apply Finset.sum_congr rfl
  intro k hk
  unfold coeff
  rw [Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

theorem coeff_conj (a b : α → ℂ) (k : ℕ) :
    coeff (fun i => (starRingEnd ℂ) (a i)) (fun i => (starRingEnd ℂ) (b i)) k =
      (starRingEnd ℂ) (coeff a b k) := by
  classical
  simp only [coeff, switchedProd, map_sum, map_mul, map_prod]

theorem gram2_normsum (a b : α → ℂ) :
    (∑ e : Equiv.Perm α, ∏ i, (a i*(starRingEnd ℂ) (a (e i))+
        b i*(starRingEnd ℂ) (b (e i)))) =
      ∑ k ∈ Finset.range (Fintype.card α+1),
        weight (α:=α) k • (Complex.normSq (coeff a b k) : ℂ) := by
  classical
  rw [permanent_coefficients a b (fun i => (starRingEnd ℂ) (a i))
    (fun i => (starRingEnd ℂ) (b i))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_conj,Complex.mul_conj]

#print axioms permanent_coefficients
#print axioms gram2_normsum

end
end OSP.MarcusCoefficients
