import ThrackleCharges
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OSP.Thrackle
open scoped BigOperators

variable {V F : Type*} [Fintype V] [Fintype F]

def longCorners (corner : V → F → ℕ) (v : V) : ℕ := ∑ f, corner v f

def cornerPayment (degree : V → ℕ) (corner : V → F → ℕ) (v : V) (f : F) : ℚ :=
  if degree v = 2 then (corner v f : ℚ) / longCorners corner v else 0

def highCorners (degree : V → ℕ) (corner : V → F → ℕ) (f : F) : ℚ :=
  ∑ v, if 4 ≤ degree v then (corner v f : ℚ) else 0

def totalFaceWeight (degree : V → ℕ) (corner : V → F → ℕ) (f : F) : ℚ :=
  ∑ v, cornerPayment degree corner v f

def vertexSlack (degree : V → ℕ) (corner : V → F → ℕ) (v : V) : ℚ :=
  if 4 ≤ degree v then (degree v : ℚ) - 3 - (longCorners corner v : ℚ)/4 else 0

theorem cornerPayment_sum (degree : V → ℕ) (corner : V → F → ℕ)
    (h : ∀ v, degree v = 2 → 0 < longCorners corner v) (v : V) :
    (∑ f, cornerPayment degree corner v f) = (if degree v = 2 then 1 else 0) := by
  by_cases hv : degree v = 2
  · have hpos : (longCorners corner v : ℚ) ≠ 0 := by
      exact_mod_cast (h v hv).ne'
    simp only [cornerPayment, hv, if_true, ← Finset.sum_div]
    rw [← Nat.cast_sum, ← longCorners]
    exact div_self hpos
  · simp [cornerPayment, hv]

theorem vertexSlack_nonneg (degree : V → ℕ) (corner : V → F → ℕ)
    (h : ∀ v, longCorners corner v ≤ degree v) (v : V) :
    0 ≤ vertexSlack degree corner v := by
  by_cases hv : 4 ≤ degree v
  · rw [vertexSlack, if_pos hv]
    have h₁ : (4 : ℚ) ≤ degree v := by exact_mod_cast hv
    have h₂ : (longCorners corner v : ℚ) ≤ degree v := by exact_mod_cast h v
    linarith
  · simp [vertexSlack, hv]

theorem global_slack_identity (degree : V → ℕ) (corner : V → F → ℕ) (u : F → ℚ)
    (hmin : ∀ v, 2 ≤ degree v)
    (hpay : ∀ v, degree v = 2 → 0 < longCorners corner v) :
    (∑ f, faceSlack (u f) (highCorners degree corner f) (totalFaceWeight degree corner f)) +
      (∑ v, vertexSlack degree corner v) =
    9*(∑ f, u f) + (∑ v, ((degree v : ℚ) - 3)) := by
  classical
  have hQ : (∑ f, totalFaceWeight degree corner f) =
      ∑ v, (if degree v = 2 then (1 : ℚ) else 0) := by
    unfold totalFaceWeight
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact cornerPayment_sum degree corner hpay v
  have hA : (∑ f, highCorners degree corner f) =
      ∑ v, if 4 ≤ degree v then (longCorners corner v : ℚ) else 0 := by
    unfold highCorners
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : 4 ≤ degree v
    · simp only [hv, if_true, longCorners, Nat.cast_sum]
    · simp [hv]
  simp only [faceSlack, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [hQ,hA, ← add_sub_assoc]
  calc
    _ = 9*(∑ f, u f) + ∑ v, ((if 4 ≤ degree v then (longCorners corner v : ℚ) else 0)/4
         - (if degree v = 2 then 1 else 0) + vertexSlack degree corner v) := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    _ = _ := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      have hm := hmin v
      by_cases hh : 4 ≤ degree v
      · have hn : degree v ≠ 2 := by omega
        simp [vertexSlack,hh,hn]
      · have hcase : degree v = 2 ∨ degree v = 3 := by omega
        rcases hcase with ht | ht <;> norm_num [vertexSlack,hh,ht]

theorem close_from_corner_data (degree : V → ℕ) (corner : V → F → ℕ) (u : F → ℚ)
    (m f chi : ℚ) (hmin : ∀ v, 2 ≤ degree v)
    (hpay : ∀ v, degree v = 2 → 0 < longCorners corner v)
    (hdeg : (∑ v, (degree v : ℚ)) = 2*m)
    (heuler : (Fintype.card V : ℚ) - m + f = chi)
    (hU : (∑ g, u g) = 2*m - 10*f)
    (hcost : (∑ g, u g) ≤ 6*((∑ g, faceSlack (u g) (highCorners degree corner g)
      (totalFaceWeight degree corner g)) + ∑ v, vertexSlack degree corner v)) :
    206*m + 265*chi ≤ 256*(Fintype.card V : ℚ) := by
  refine close_charge_from_euler (Fintype.card V) m f chi _ _ heuler hU hcost ?_
  rw [global_slack_identity degree corner u hmin hpay, Finset.sum_sub_distrib, hdeg]
  simp [Finset.sum_const]
  ring

#print axioms OSP.Thrackle.global_slack_identity
#print axioms OSP.Thrackle.close_from_corner_data
end OSP.Thrackle
