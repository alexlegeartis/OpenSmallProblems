import PaleyFinite
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Totient
open scoped Pointwise BigOperators
namespace OSP.Paley

noncomputable def primitives (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  open Classical in Finset.univ.filter (fun x => IsPrimitiveRoot x (p-1))

noncomputable def nonresidues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter (fun x => quadraticChar (ZMod p) x = -1)

theorem primitive_nonresidue (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    primitives p ⊆ nonresidues p := by
  classical
  intro x hx
  have hx' : IsPrimitiveRoot x (p-1) := (Finset.mem_filter.mp hx).2
  have hn : x ≠ 0 := by
    rintro rfl
    have h := hx'.pow_eq_one
    rw [zero_pow (by omega : p-1 ≠ 0)] at h
    exact zero_ne_one h
  have hn2 : ¬ x^(p/2)=1 := by
    intro h
    have hd := hx'.dvd_of_pow_eq_one _ h
    have hl : p/2 < p-1 := by omega
    have hpos : 0 < p/2 := by omega
    exact (not_le_of_gt hl) (Nat.le_of_dvd hpos hd)
  have hn3 : ¬ IsSquare x := fun h => hn2 ((ZMod.euler_criterion p hn).mp h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (quadraticChar_neg_one_iff_not_isSquare).mpr hn3⟩

theorem odd_zmod_pair (p : ℕ) [Fact p.Prime] (hp : 2 < p) {x : ZMod p} (hx : x ≠ 0) :
    x ≠ -x := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2:ℕ):ZMod p)=0 := by simpa using h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h'))
  intro h
  apply hx
  have hp : (2 : ZMod p)*x = 0 := by
    rw [two_mul]
    exact (congrArg (· + x) h).trans (neg_add_cancel x)
  exact (mul_eq_zero.mp hp).resolve_left h2

noncomputable def primitiveDensity (p : ℕ) : ℝ := (p-1).totient / ((p-1:ℕ):ℝ)

#print axioms primitive_nonresidue
#print axioms odd_zmod_pair
end OSP.Paley

open scoped Pointwise BigOperators
namespace OSP.Paley

theorem primitiveDensity_pos_le (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    0 < primitiveDensity p ∧ primitiveDensity p ≤ 1/2 := by
  have hp' : 0 < p-1 := by omega
  have hpp : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hp'
  have hphi := Nat.totient_pos.mpr hp'
  refine ⟨div_pos (by exact_mod_cast hphi) hpp,?_⟩
  have ho : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (@Fact.out p.Prime _)).resolve_left (by omega)
  have hd : 2 ∣ p-1 := by exact ⟨p/2,by omega⟩
  have hb : (p-1).totient ≤ (p-1)/2 := by
    rw [Nat.totient_eq_card_coprime, ← Finset.card_range ((p-1)/2)]
    have nodiv (i:ℕ) (hi : (p-1).Coprime i) : ¬ 2 ∣ i := by
      intro hi'
      have hh := Nat.dvd_gcd hd hi'
      rw [hi.gcd_eq_one] at hh
      omega
    apply Finset.card_le_card_of_injOn (fun x : ℕ => x/2)
    · intro i hi
      have hm := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hv := Finset.mem_range.mpr (show i/2 < (p-1)/2 by omega)
      exact hv
    · intro i hi j hj he
      have hni := nodiv i (Finset.mem_filter.mp hi).2
      have hnj := nodiv j (Finset.mem_filter.mp hj).2
      change i/2=j/2 at he
      omega
  unfold primitiveDensity
  apply (div_le_iff₀ hpp).2
  have hc : 2*((p-1).totient) ≤ p-1 := by omega
  have hc' : (2:ℝ)*((p-1).totient:ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast hc
  linarith

end OSP.Paley

namespace OSP.Paley

theorem primitives_card (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (primitives p).card = (p-1).totient := by
  classical
  have hpos : 0 < p-1 := by omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hm : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime (@Fact.out p.Prime _)]
  have hgu : IsPrimitiveRoot g (p-1) := IsPrimitiveRoot.iff_orderOf.mpr (hg.trans hm)
  have hgf : IsPrimitiveRoot (g:ZMod p) (p-1) := by
    refine ⟨?_,?_⟩
    · simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hgu.pow_eq_one
    · intro n hn
      apply hgu.dvd_of_pow_eq_one
      apply Units.ext
      simpa using hn
  have he : primitives p = primitiveRoots (p-1) (ZMod p) := by
    ext x
    rw [mem_primitiveRoots hpos]
    simp [primitives]
  rw [he]
  exact hgf.card_primitiveRoots

#print axioms primitives_card
end OSP.Paley
