import MarcusFiniteGaussian
open scoped BigOperators
open OSP.MarcusFiniteGaussian OSP.MarcusColorMoment

namespace OSP.MarcusFiniteGram
noncomputable section
variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

omit [DecidableEq α] [Fintype κ] in
theorem profile_le (s : α → κ) (j : κ) : profile s j ≤ Fintype.card α :=
  Fintype.card_subtype_le (fun i => s i=j)

omit [DecidableEq α] in
theorem profile_mono (s : α → κ) (z : κ → ℂ) :
    ∏ j, z j^(profile s j) = ∏ i, z (s i) := by
  rw [← Fintype.prod_fiberwise' s z]
  simp [profile,OSP.MarcusColorMoment.Part,Finset.prod_const]; rfl

theorem linear_product (a : α → κ → ℂ) (z : κ → ℂ) :
    (∏ i, ∑ j, a i j * z j) =
      ∑ s : α → κ, term a s * ∏ j, z j^(profile s j) := by
  rw [Fintype.prod_sum (fun (i : α) (j : κ) => a i j * z j)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [term,profile_mono,Finset.prod_mul_distrib]

def expectation (F : (κ → Sample) → ℂ) : ℂ :=
  ∑ w : κ → Sample, (∏ j, massC (w j))*F w

theorem expectation_gram (a : α → κ → ℂ) (hn : Fintype.card α≤6) :
    expectation (fun w : κ → Sample =>
      (∏ i, ∑ j, a i j * sample (w j)) *
        (starRingEnd ℂ) (∏ i, ∑ j, a i j * sample (w j))) =
        ∑ e : Equiv.Perm α, ∏ i, ∑ j, a i j * (starRingEnd ℂ) (a (e i) j) := by
  classical
  rw [color_perm_expansion a (fun i j => (starRingEnd ℂ) (a i j))]
  conv_rhs => rw [Finset.sum_comm]
  simp only [expectation,linear_product,map_sum,map_mul,map_prod,map_pow]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have H (w : κ → Sample) :
      (∏ j, massC (w j)) *
        ((term a t * ∏ j, sample (w j) ^ profile t j) *
          ((starRingEnd ℂ) (term a s) * ∏ j, (starRingEnd ℂ) (sample (w j)) ^ profile s j)) =
        (term a t * (starRingEnd ℂ) (term a s)) *
          ∏ j, massC (w j) * sample (w j) ^ profile t j *
            (starRingEnd ℂ) (sample (w j)) ^ profile s j := by
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [H]
  rw [← Finset.mul_sum]
  change ((term a t * (starRingEnd ℂ) (term a s)) * moment (profile t) (profile s)) = _
  rw [independent_mixed _ _ (fun j => (profile_le t j).trans hn) (fun j => (profile_le s j).trans hn)]
  have HC : term (fun i j => (starRingEnd ℂ) (a i j)) s = (starRingEnd ℂ) (term a s) := by
    simp only [term,map_prod]
  rw [HC]
  by_cases hh : profile t=profile s
  · rw [if_pos hh,if_pos hh,nsmul_eq_mul,weight]
    push_cast
    ring
  · simp [hh]

#print axioms expectation_gram
end
end OSP.MarcusFiniteGram
