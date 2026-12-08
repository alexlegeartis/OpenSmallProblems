import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

open Polynomial Module
open scoped IntermediateField
namespace OSP.Fuglede

theorem coprime_conductor_minpoly_tower {e q : ℕ} [NeZero e] [NeZero q] (hcop : e.Coprime q)
    (K L : Type*) [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {e} ℚ K] [IsCyclotomicExtension {q} K L]
    (z : L) (hz : IsPrimitiveRoot z q) :
    minpoly K z=cyclotomic q K := by
  letI : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {e} ℚ K
  letI : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {q} K L
  letI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  have hE : 0<e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hQ : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hi : Irreducible (cyclotomic (e.lcm q) ℚ) :=
    cyclotomic.irreducible_rat (Nat.lcm_pos hE hQ)
  have heZ : IsPrimitiveRoot (algebraMap K L (IsCyclotomicExtension.zeta e ℚ K)) e :=
    (IsCyclotomicExtension.zeta_spec e ℚ K).map_of_injective (algebraMap K L).injective
  have hl := heZ.lcm_totient_le_finrank (K := ℚ) hz hi
  rw [hcop.lcm_eq_mul,Nat.totient_mul hcop,←Module.finrank_mul_finrank ℚ K L,
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hE)] at hl
  have hRel : q.totient≤finrank K L :=
    Nat.le_of_mul_le_mul_left hl (Nat.totient_pos.mpr hE)
  have hzint : IsIntegral K z := (IsCyclotomicExtension.integral {q} K L).isIntegral z
  have hdiv : minpoly K z∣cyclotomic q K := by
    apply minpoly.dvd K z
    rw [←eval_map_algebraMap,←IsRoot.def,map_cyclotomic,isRoot_cyclotomic_iff]
    exact hz
  have hrank : finrank K L=(minpoly K z).natDegree := by
    rw [(hz.powerBasis K).finrank,IsPrimitiveRoot.powerBasis_dim]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzint) (cyclotomic.monic q K) hdiv
  rw [natDegree_cyclotomic,←hrank]
  exact hRel

theorem coprime_conductor_minpoly {e q : ℕ} [NeZero e] [NeZero q] (hcop : e.Coprime q)
    (u z : ℂ) (hu : IsPrimitiveRoot u e) (hz : IsPrimitiveRoot z q) :
    minpoly ℚ⟮u⟯ z=cyclotomic q ℚ⟮u⟯ := by
  let K := ℚ⟮u⟯
  let L := K⟮z⟯
  have ue : IsIntegral ℚ u := (hu.isIntegral (NeZero.pos e)).tower_top
  have ze : IsIntegral K z := (hz.isIntegral (NeZero.pos q)).tower_top
  letI : IsCyclotomicExtension {e} ℚ K := by
    change IsCyclotomicExtension {e} ℚ (IntermediateField.adjoin ℚ {u}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ue.isAlgebraic]
    exact hu.adjoin_isCyclotomicExtension ℚ
  letI : IsCyclotomicExtension {q} K L := by
    change IsCyclotomicExtension {q} K (IntermediateField.adjoin K {z}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ze.isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension K
  let z' : L := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hz' : IsPrimitiveRoot z' q := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.1
    exact hz
  have h := coprime_conductor_minpoly_tower hcop K L z' hz'
  have he : minpoly K z'=minpoly K z := (minpoly.algHom_eq L.val L.val.injective z').symm
  rwa [he] at h

#print axioms coprime_conductor_minpoly
end OSP.Fuglede
