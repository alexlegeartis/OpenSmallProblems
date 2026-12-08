import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

open Finset
namespace OSP.Frankl

/-- Common multiples of a single positive denominator realize all rational
    probabilities simultaneously as exact nonnegative integer counts. -/
theorem exact_counts_joint {P β : Type*} [Fintype P] [Fintype β]
    (q : P→β→ℚ) (h0 : ∀ p b, 0≤q p b)
    (hs : ∀ p, ∑ b,q p b=1) :
    ∃ δ : ℕ, 0<δ ∧ ∀ n : ℕ, ∃ m : P→β→ℕ,
      (∀ p, ∑ b,m p b=δ*n) ∧ ∀ p b, (m p b:ℚ)=(δ*n:ℕ)*q p b := by
  classical
  let δ := ∏ x : P×β,(q x.1 x.2).den
  have hδ : 0<δ := prod_pos fun x _ => (q x.1 x.2).den_pos
  refine ⟨δ,hδ,fun n => ?_⟩
  have hd (p : P) (b : β) : (q p b).den∣δ := by
    exact dvd_prod_of_mem (fun x : P×β => (q x.1 x.2).den) (mem_univ (p,b))
  choose e he using hd
  let m := fun p b => n*e p b*(q p b).num.toNat
  have hM (p : P) (b : β) : (m p b : ℚ)=(δ*n:ℕ)*q p b := by
    have hn : 0≤(q p b).num := Rat.num_nonneg.mpr (h0 p b)
    have hN : ((q p b).num.toNat : ℚ) = (q p b).num := by exact_mod_cast Int.toNat_of_nonneg hn
    have hrepr : ((q p b).num : ℚ)/(q p b).den = q p b := by
      simpa [Rat.divInt_eq_div] using (q p b).num_divInt_den
    have hdpos : (0:ℚ)<(q p b).den := by exact_mod_cast (q p b).den_pos
    have heq : ((q p b).num : ℚ)=q p b*(q p b).den := (div_eq_iff hdpos.ne').mp hrepr
    dsimp [m]
    push_cast
    rw [hN,heq]
    have hr : (δ:ℚ)=(q p b).den*e p b := by exact_mod_cast he p b
    rw [hr]
    ring
  refine ⟨m,fun p=>?_,hM⟩
  exact_mod_cast (show ((∑ b,m p b : ℕ):ℚ)=(δ*n:ℕ) by
    push_cast
    rw [show (∑ b,(m p b:ℚ)) = ∑ b,(δ*n:ℕ)*q p b from sum_congr rfl (fun b _=>hM p b),← mul_sum,hs p,mul_one,Nat.cast_mul])

#print axioms exact_counts_joint
end OSP.Frankl
