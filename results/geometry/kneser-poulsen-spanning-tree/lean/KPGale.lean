import KPWitness
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
open scoped BigOperators
namespace OSP.KPWitness

def ev (u : Fin 7 → ℝ) (i : Fin 9) : ℝ := ∑ k, (aff i k : ℝ) * u k
def recov (y : Fin 9 → ℝ) (k : Fin 7) : ℝ :=
  ∑ j : Fin 7, (inverse k j : ℝ) * y (sel j)
def sumG (v : Fin 9 → ℝ) (k : Fin 2) : ℝ :=
  ∑ i, (gale i k : ℝ) * v i

theorem sumG_mul_ev (u : Fin 7 → ℝ) (k : Fin 2) : sumG (ev u) k = 0 := by
  simp only [sumG, ev, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have h : ∑ i : Fin 9, (gale i k : ℝ) * (aff i j : ℝ) = 0 := by
    exact_mod_cast checked_dependency k j
  rw [h, zero_mul]

theorem eval_recov_sel (y : Fin 9 → ℝ) (i : Fin 7) : ev (recov y) (sel i) = y (sel i) := by
  classical
  simp only [ev, recov, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc]
  simp_rw [← Finset.sum_mul]
  have h (j : Fin 7) : ∑ k : Fin 7, (aff (sel i) k : ℝ) * (inverse k j : ℝ) =
      if i = j then 1 else 0 := by
    have hh := checked_right_inverse i j
    split_ifs at hh ⊢ <;> exact_mod_cast hh
  simp [h]

theorem recov_eval (u : Fin 7 → ℝ) (i : Fin 7) : recov (ev u) i = u i := by
  classical
  simp only [ev, recov, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc]
  simp_rw [← Finset.sum_mul]
  have h (j : Fin 7) : ∑ k : Fin 7, (inverse i k : ℝ) * (aff (sel k) j : ℝ) =
      if i = j then 1 else 0 := by
    have hh := checked_inverse i j
    split_ifs at hh ⊢ <;> exact_mod_cast hh
  simp [h]

theorem marker_cancels (u : Fin 9 → ℝ) (hsel : ∀ j : Fin 7, u (sel j) = 0)
    (hG : ∀ k, sumG u k = 0) : u = 0 := by
  have h0 := hsel 0
  have h2 := hsel 1
  have h3 := hsel 2
  have h4 := hsel 3
  have h5 := hsel 4
  have h7 := hsel 5
  have h8 := hsel 6
  change u 0 = 0 at h0
  change u 2 = 0 at h2
  change u 3 = 0 at h3
  change u 4 = 0 at h4
  change u 5 = 0 at h5
  change u 7 = 0 at h7
  change u 8 = 0 at h8
  have h (k : Fin 2) : (gale 1 k : ℝ)*u 1 + (gale 6 k : ℝ)*u 6 = 0 := by
    simpa [sumG, Fin.sum_univ_succ, h0,h2,h3,h4,h5,h7,h8] using hG k
  have hi := h 0
  have hj := h 1
  have hdet : (gale 1 0 : ℝ)*(gale 6 1 : ℝ) -
      (gale 1 1 : ℝ)*(gale 6 0 : ℝ) ≠ 0 := by
    exact_mod_cast (show gale 1 0 * gale 6 1 - gale 1 1 * gale 6 0 ≠ 0 by decide +kernel)
  have h1 : u 1 = 0 := by
    by_contra hne
    have := mul_ne_zero hdet hne
    exact this (by linear_combination (gale 6 1 : ℝ)*hi - (gale 6 0 : ℝ)*hj)
  have h6 : u 6 = 0 := by
    by_contra hne
    have := mul_ne_zero hdet hne
    exact this (by linear_combination (gale 1 0 : ℝ)*hj - (gale 1 1 : ℝ)*hi)
  funext i
  fin_cases i <;> assumption

theorem gale_image (y : Fin 9 → ℝ) : (∃ u, ev u = y) ↔ ∀ k, sumG y k = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ k
    exact sumG_mul_ev u k
  · intro hy
    refine ⟨recov y, ?_⟩
    have h := marker_cancels (fun i => ev (recov y) i - y i)
      (fun i => sub_eq_zero.mpr (eval_recov_sel y i)) (fun k => by
        simp only [sumG, mul_sub, Finset.sum_sub_distrib]
        have a := sumG_mul_ev (recov y) k
        have b := hy k
        unfold sumG at a b
        rw [a,b,sub_zero])
    funext i
    exact sub_eq_zero.mp (congrFun h i)

#print axioms gale_image
#print axioms recov_eval
end OSP.KPWitness
