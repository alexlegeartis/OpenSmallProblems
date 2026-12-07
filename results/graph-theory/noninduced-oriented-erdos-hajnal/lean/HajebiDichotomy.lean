import HajebiFamilyBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

set_option autoImplicit false

open scoped Classical
namespace OSP.HajebiCore

noncomputable def alphaAcyclic {n : ℕ} (D : Digraph (Fin n)) : ℕ :=
  Nat.findGreatest (AcyclicSetOfSize D) n
noncomputable def alphaIndependent {n : ℕ} (D : Digraph (Fin n)) : ℕ :=
  Nat.findGreatest (IndependentOfSize D) n
def Colorable {n : ℕ} (D : Digraph (Fin n)) (q : ℕ) : Prop :=
  ∃ col : Fin n → Fin q, AcyclicColoring D col
noncomputable def chiAcyclic {n : ℕ} (D : Digraph (Fin n)) : ℕ :=
  if h : ∃ q, Colorable D q then Nat.find h else 0

theorem alphaAcyclic_attained {n : ℕ} (D : Digraph (Fin n)) :
    AcyclicSetOfSize D (alphaAcyclic D) := by
  apply Nat.findGreatest_spec (m := 0) (Nat.zero_le _)
  refine ⟨Fin.elim0, fun {i} _ _ => Fin.elim0 i, ?_⟩
  apply independent_is_acyclic
  intro x y hx _
  obtain ⟨j,_⟩ := hx
  exact Fin.elim0 j

theorem alphaIndependent_attained {n : ℕ} (D : Digraph (Fin n)) :
    IndependentOfSize D (alphaIndependent D) := by
  apply Nat.findGreatest_spec (m := 0) (Nat.zero_le _)
  refine ⟨Fin.elim0, fun {i} _ _ => Fin.elim0 i, ?_⟩
  intro x y hx _
  obtain ⟨j,_⟩ := hx
  exact Fin.elim0 j

theorem alphaAcyclic_max {n a : ℕ} {D : Digraph (Fin n)} (h : AcyclicSetOfSize D a) :
    a ≤ alphaAcyclic D := by
  obtain ⟨f,hf,ha⟩ := h
  have hle : a ≤ n := by simpa using Fintype.card_le_of_injective f hf
  exact Nat.le_findGreatest hle ⟨f,hf,ha⟩

theorem alphaIndependent_max {n a : ℕ} {D : Digraph (Fin n)} (h : IndependentOfSize D a) :
    a ≤ alphaIndependent D := by
  obtain ⟨f,hf,ha⟩ := h
  have hle : a ≤ n := by simpa using Fintype.card_le_of_injective f hf
  exact Nat.le_findGreatest hle ⟨f,hf,ha⟩

theorem alphaIndependent_pos {n : ℕ} {D : Digraph (Fin n)} (hn : 0 < n) (hor : Oriented D) :
    0 < alphaIndependent D := by
  apply Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
  apply alphaIndependent_max
  refine ⟨fun _ => ⟨0,hn⟩,?_,?_⟩
  · intro x y _
    exact Subsingleton.elim _ _
  · intro x y hx hy
    obtain ⟨_,rfl⟩ := hx
    obtain ⟨_,rfl⟩ := hy
    exact hor.1 _

theorem chiAcyclic_attained {n : ℕ} {D : Digraph (Fin n)} (hor : Oriented D) :
    Colorable D (chiAcyclic D) := by
  have h : ∃ q, Colorable D q := ⟨n,id,singleton_coloring hor⟩
  simpa only [chiAcyclic,dif_pos h] using (Nat.find_spec h)

theorem chiAcyclic_min {n q : ℕ} {D : Digraph (Fin n)} (h : Colorable D q) :
    chiAcyclic D ≤ q := by
  have he : ∃ q, Colorable D q := ⟨q,h⟩
  simpa only [chiAcyclic,dif_pos he] using (Nat.find_min' he h)

noncomputable def degreeFor (k : ℕ) : ℕ := 2^(k-1)
noncomputable def powerFor (k : ℕ) : ℕ := 8*(degreeFor k*(degreeFor k+2)+1)
theorem powerFor_pos (k : ℕ) : 0 < powerFor k := by unfold powerFor; positivity

theorem real_bounds_of_nat_bounds {n a q p : ℕ} (hp : 0 < p)
    (ha : n ≤ a^p) (hq : q^p ≤ n^(p-1)) :
    (n:ℝ)^(1/(p:ℝ)) ≤ a ∧ (q:ℝ) ≤ (n:ℝ)^(1-(1/(p:ℝ))) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hpos : 0 ≤ (1:ℝ)/p := by positivity
  have hA : (n:ℝ) ≤ (a:ℝ)^p := by exact_mod_cast ha
  have hQ : (q:ℝ)^p ≤ (n:ℝ)^(p-1) := by exact_mod_cast hq
  have hm : (p:ℝ)*(1/(p:ℝ))=1 := by field_simp
  have hm' : ((p:ℝ)-1)*(1/(p:ℝ))=1-(1/(p:ℝ)) := by
    rw [sub_mul,hm,one_mul]
  have hAr := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n) hA hpos
  have hQr := Real.rpow_le_rpow (by positivity : 0 ≤ (q:ℝ)^p) hQ hpos
  have hsub : (((p-1:ℕ):ℝ))=(p:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
  rw [← Real.rpow_natCast (a:ℝ) p, ← Real.rpow_mul (by positivity),hm, Real.rpow_one] at hAr
  rw [← Real.rpow_natCast (q:ℝ) p, ← Real.rpow_natCast (n:ℝ) (p-1),
    ← Real.rpow_mul (by positivity : (0:ℝ) ≤ q), ← Real.rpow_mul (by positivity : (0:ℝ) ≤ n),
    hm,hsub,hm',Real.rpow_one] at hQr
  exact ⟨hAr,hQr⟩

theorem positive_real_powers {k n : ℕ} {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (ha : AcyclicOn H (fun _ => True)) (hD : Oriented D) (hf : ¬SubdigraphCopy H D) :
    (n:ℝ)^(1/(powerFor k:ℝ)) ≤ alphaAcyclic D ∧
      (chiAcyclic D:ℝ) ≤ (n:ℝ)^(1-(1/(powerFor k:ℝ))) := by
  obtain ⟨a,q,hsa,haq,hqq,col,hcol⟩ := acyclic_forbidden_common_unit_power ha hD hf
  have hbound := real_bounds_of_nat_bounds (powerFor_pos k)
    (show n ≤ a^(powerFor k) from haq) (show q^(powerFor k) ≤ n^(powerFor k-1) from hqq)
  exact ⟨hbound.1.trans (by exact_mod_cast alphaAcyclic_max hsa),
    (by exact_mod_cast chiAcyclic_min ⟨col,hcol⟩ : (chiAcyclic D:ℝ) ≤ q).trans hbound.2⟩

theorem negative_real_powers {p : ℕ} {k : Fin p → ℕ} (H : (i : Fin p) → Digraph (Fin (k i)))
    (hor : ∀ i, Oriented (H i)) (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : CofinalAmplificationInput) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n > N, ∃ D : Digraph (Fin n), Oriented D ∧ (∀ i, ¬SubdigraphCopy (H i) D) ∧
      (alphaAcyclic D:ℝ) < (n:ℝ)^ε ∧ (n:ℝ)^(1-ε) < chiAcyclic D := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/ε)
  have hεc : 1 < ε*(c:ℝ) := by
    have hh := (div_lt_iff₀ he).mp hc
    linarith
  have hcR : (0:ℝ) < c := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos he.le h]
  have hc0 : 0 < c := by exact_mod_cast hcR
  obtain ⟨n,hn,D,hD,hno,ha,hq⟩ := cofinal_nonacyclic_family_counterexamples H hor hcyc amplify c (max N 1) hc0
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  obtain ⟨s,hs,hsD⟩ := alphaAcyclic_attained D
  obtain ⟨col,hcol⟩ := chiAcyclic_attained hD
  have ha' : (alphaAcyclic D:ℝ)^c < n := by exact_mod_cast ha _ s hs hsD
  have hq' : (n:ℝ)^(c-1) < (chiAcyclic D:ℝ)^c := by exact_mod_cast hq _ col hcol
  refine ⟨n,by omega,D,hD,hno,?_,?_⟩
  · by_contra! hbad
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _ : 0≤(n:ℝ)^ε) hbad hcR.le
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ n), Real.rpow_natCast] at hh
    have hh' := Real.rpow_le_rpow_of_exponent_le hnR hεc.le
    rw [Real.rpow_one] at hh'
    exact (not_le_of_gt ha') (hh'.trans hh)
  · by_contra! hbad
    have hh := Real.rpow_le_rpow (by positivity : 0≤(chiAcyclic D:ℝ)) hbad hcR.le
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ n), Real.rpow_natCast] at hh
    have hsub : (((c-1:ℕ):ℝ))=(c:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ c)
    have hle : (1-ε)*(c:ℝ) ≤ ((c-1:ℕ):ℝ) := by rw [hsub]; nlinarith
    have hh' := Real.rpow_le_rpow_of_exponent_le hnR hle
    rw [Real.rpow_natCast] at hh'
    exact (not_le_of_gt hq') (hh.trans hh')

end OSP.HajebiCore

namespace OSP.HajebiCore

theorem polynomial_nat_envelope (P : Polynomial ℝ) :
    ∃ B d : ℕ, ∀ x : ℝ, 1 ≤ x → P.eval x ≤ B*x^d := by
  let d := P.natDegree
  let B : ℕ := ⌈∑ i ∈ Finset.range (d+1), |P.coeff i|⌉₊
  refine ⟨B,d,?_⟩
  intro x hx
  rw [Polynomial.eval_eq_sum_range]
  change (∑ i ∈ Finset.range (d+1), P.coeff i * x^i) ≤ (B:ℝ)*x^d
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), |P.coeff i| * x^d := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hid) (abs_nonneg _))
    _ = (∑ i ∈ Finset.range (d+1), |P.coeff i|)*x^d := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

def FamilyPowerBound {p : ℕ} {k : Fin p → ℕ}
    (H : (i : Fin p) → Digraph (Fin (k i))) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → Oriented D →
    (∀ i, ¬ SubdigraphCopy (H i) D) →
    (n:ℝ)^ε ≤ alphaAcyclic D ∧ (chiAcyclic D:ℝ) ≤ (n:ℝ)^(1-ε)
def FamilyPolynomialBound {p : ℕ} {k : Fin p → ℕ}
    (H : (i : Fin p) → Digraph (Fin (k i))) : Prop :=
  ∃ P : Polynomial ℝ, ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → Oriented D →
    (∀ i, ¬ SubdigraphCopy (H i) D) → (chiAcyclic D:ℝ) ≤ P.eval (alphaIndependent D : ℝ)

theorem positive_family_powers {p : ℕ} {k : Fin p → ℕ}
    {H : (i : Fin p) → Digraph (Fin (k i))}
    (ha : ∃ i, AcyclicOn (H i) (fun _ => True)) : FamilyPowerBound H := by
  obtain ⟨i,hi⟩ := ha
  have hp : (0:ℝ) < powerFor (k i) := by exact_mod_cast powerFor_pos (k i)
  exact ⟨1/(powerFor (k i):ℝ), by positivity,
    fun _ _ _ hD hf => positive_real_powers hi hD (hf i)⟩

theorem positive_family_polynomial {p : ℕ} {k : Fin p → ℕ}
    {H : (i : Fin p) → Digraph (Fin (k i))}
    (ha : ∃ i, AcyclicOn (H i) (fun _ => True)) : FamilyPolynomialBound H := by
  obtain ⟨i,hi⟩ := ha
  let K := degreeFor (k i)
  refine ⟨Polynomial.C (((K+2)^K : ℕ):ℝ)*Polynomial.X^K,?_⟩
  intro n D hn hD hf
  have hA := alphaIndependent_pos hn hD
  obtain ⟨q,hq,col,hcol⟩ := acyclic_forbidden_polynomial hi hD (hf i)
    (fun _ => alphaIndependent_max)
  rw [max_eq_right (by omega : 1 ≤ alphaIndependent D)] at hq
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  have hq' : (q:ℝ) ≤ (((K+2)^K : ℕ):ℝ) * (alphaIndependent D:ℝ)^K := by
    exact_mod_cast hq
  exact (by exact_mod_cast chiAcyclic_min ⟨col,hcol⟩ : (chiAcyclic D:ℝ) ≤ q).trans hq'

theorem negative_family_polynomial {p : ℕ} {k : Fin p → ℕ}
    (H : (i : Fin p) → Digraph (Fin (k i))) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True)) (amp : CofinalAmplificationInput) :
    ¬ FamilyPolynomialBound H := by
  rintro ⟨P,hP⟩
  obtain ⟨B,d,hBd⟩ := polynomial_nat_envelope P
  obtain ⟨n,hn,D,hD,hfree,h⟩ := cofinal_nonacyclic_family_no_polynomial H hor hcyc amp B d 0
  have ha := alphaIndependent_pos hn hD
  obtain ⟨s,hs,hind⟩ := alphaIndependent_attained D
  obtain ⟨c,hc⟩ := chiAcyclic_attained hD
  have hbad := h _ _ s hs hind c hc
  rw [max_eq_right (by omega : 1 ≤ alphaIndependent D)] at hbad
  have hbad' : (B:ℝ)*(alphaIndependent D:ℝ)^d < chiAcyclic D := by exact_mod_cast hbad
  have hA : 1 ≤ (alphaIndependent D:ℝ) := by exact_mod_cast (show 1 ≤ alphaIndependent D by omega)
  exact (not_le_of_gt hbad') ((hP n D hn hD hfree).trans (hBd _ hA))

/-- Theorem 1, family form, including the exact real-power and arbitrary real
polynomial conclusions for every nonempty host graph. -/
theorem noninduced_family_dichotomy {p : ℕ} {k : Fin p → ℕ}
    (H : (i : Fin p) → Digraph (Fin (k i))) (hor : ∀ i, Oriented (H i))
    (amplify : CofinalAmplificationInput) :
    ((∃ i, AcyclicOn (H i) (fun _ => True)) ↔ FamilyPowerBound H) ∧
    ((∃ i, AcyclicOn (H i) (fun _ => True)) ↔ FamilyPolynomialBound H) := by
  refine ⟨⟨positive_family_powers,?_⟩,⟨positive_family_polynomial,?_⟩⟩
  · rintro ⟨ε,he,hb⟩
    by_contra! hcyc
    obtain ⟨n,hn,D,hD,hfree,hbad,_⟩ := negative_real_powers H hor hcyc amplify he 0
    exact (not_le_of_gt hbad) (hb n D hn hD hfree).1
  · intro h
    by_contra! hcyc
    exact negative_family_polynomial H hor hcyc amplify h

def PowerBound {k : ℕ} (H : Digraph (Fin k)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → Oriented D →
    ¬ SubdigraphCopy H D → (n:ℝ)^ε ≤ alphaAcyclic D ∧
      (chiAcyclic D:ℝ) ≤ (n:ℝ)^(1-ε)
def PolynomialBound {k : ℕ} (H : Digraph (Fin k)) : Prop :=
  ∃ P : Polynomial ℝ, ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → Oriented D →
    ¬ SubdigraphCopy H D → (chiAcyclic D:ℝ) ≤ P.eval (alphaIndependent D : ℝ)

theorem noninduced_oriented_dichotomy {k : ℕ} (H : Digraph (Fin k)) (hor : Oriented H)
    (amplify : CofinalAmplificationInput) :
    (AcyclicOn H (fun _ => True) ↔ PowerBound H) ∧
    (AcyclicOn H (fun _ => True) ↔ PolynomialBound H) := by
  have h := noninduced_family_dichotomy (p := 1) (k := fun _ => k) (fun _ => H) (fun _ => hor) amplify
  unfold FamilyPowerBound FamilyPolynomialBound at h
  simpa [PowerBound,PolynomialBound] using h

/-- Proposition 2 with the published "for all sufficiently large m"
quantifier and the attained acyclic number. -/
theorem prescribed_girth_eventual (amplify : AmplificationInput)
    (r c : ℕ) (hr : 3 ≤ r) (hc : 0 < c) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ D : Digraph (Fin (m^c)), Oriented D ∧
      (∀ l, 0 < l → l < r → ¬ ClosedWalk D l) ∧ CycleIn D (fun _ => True) r ∧
      alphaAcyclic D < m := by
  obtain ⟨M,hM⟩ := amplify r c hr hc
  refine ⟨M+1,?_⟩
  intro m hm
  obtain ⟨D,ho,hsh,hcyc,hA⟩ := prescribed_girth_and_small_acyclic hr hc
    (show 0 < m by omega) (hM m (by omega) (by omega))
  obtain ⟨s,hs,hsa⟩ := alphaAcyclic_attained D
  exact ⟨D,ho,hsh,hcyc,hA _ s hs hsa⟩

#print axioms noninduced_family_dichotomy
#print axioms noninduced_oriented_dichotomy
#print axioms prescribed_girth_eventual
end OSP.HajebiCore
