import FugledeCoeff
import FugledeFrequency
import FugledeOrder

namespace OSP.Fuglede
open Polynomial
open scoped IntermediateField BigOperators

theorem equal_digit_sums {J : Type*} [Fintype J]
    (e p a n : ℕ) [NeZero e] (hp : p.Prime) (hcop : e.Coprime p)
    (u θ : ℂ) (hu : IsPrimitiveRoot u e)
    (hθ : θ^(p^a) = 1) (hneq : θ^(p^n) ≠ 1)
    (c : J → ℚ⟮u⟯) (f : J → ℕ) (hf : ∀ j, f j < p^(n+1))
    (hz : (∑ j, algebraMap ℚ⟮u⟯ ℂ (c j) * θ^(f j)) = 0)
    (d d' : Fin p) :
    (∑ j ∈ Finset.univ.filter (fun j => f j / p^n = d.val),
      algebraMap ℚ⟮u⟯ ℂ (c j) * θ^(f j % p^n)) =
    (∑ j ∈ Finset.univ.filter (fun j => f j / p^n = d'.val),
      algebraMap ℚ⟮u⟯ ℂ (c j) * θ^(f j % p^n)) := by
  obtain ⟨k,hk,_,hprim⟩ := phase_root_large_order p a n hp θ hθ hneq
  letI : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : e.Coprime (p^k) := hcop.pow_right _
  have hd : cyclotomic (p^k) ℚ⟮u⟯ ∣ frequencyPoly c f := by
    rw [← coprime_conductor_minpoly hc u θ hu hprim]
    apply minpoly.dvd
    rw [eval_frequencyPoly,hz]
  have hDeg := degree_frequencyPoly c f (p^(n+1)) (pow_pos hp.pos _) hf
  rw [fiber_frequencyPoly c f θ _ _ (pow_pos hp.pos _),
    fiber_frequencyPoly c f θ _ _ (pow_pos hp.pos _)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [cyclotomic_divisible_digits p n k hp hk (frequencyPoly c f) hDeg hd
      s d.val d'.val (Finset.mem_range.mp hs) d.isLt d'.isLt]

#print axioms equal_digit_sums
end OSP.Fuglede

