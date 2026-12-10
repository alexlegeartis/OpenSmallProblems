import MarcusPhase
import MarcusRadialNodes
open scoped BigOperators
open OSP.MarcusPhase OSP.MarcusRadialNodes

namespace OSP.MarcusFiniteGaussian
noncomputable section

def root : ℂ := Complex.exp (2 * Real.pi * Complex.I/7)
theorem root_primitive : IsPrimitiveRoot root 7 := by
  simpa [root] using Complex.isPrimitiveRoot_exp 7 (by decide)

def Sample := Fin 7 × Fin 7
instance : Fintype Sample := inferInstanceAs (Fintype (Fin 7 × Fin 7))

def massC (k : Sample) : ℂ := (mass k.1 : ℂ) / 7
def sample (k : Sample) : ℂ := (Real.sqrt (node k.1) : ℂ) * root ^ k.2.val

theorem scalar_mixed (p q : ℕ) (hp : p≤6) (hq : q≤6) :
    ∑ k : Sample, massC k * sample k^p * (starRingEnd ℂ) (sample k)^q =
      if p=q then (p.factorial:ℂ) else 0 := by
  change (∑ k : Fin 7 × Fin 7, massC k * sample k^p * (starRingEnd ℂ) (sample k)^q) = _
  rw [Fintype.sum_prod_type]
  have phase : ∑ t : Fin 7, root ^ (t.val*p) * (starRingEnd ℂ) (root ^ (t.val*q)) =
      if p=q then (7:ℂ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => root ^ (t*p) * (starRingEnd ℂ) (root ^ (t*q)))]
    exact phase_orthogonal root_primitive (by decide) (by omega) (by omega)
  calc
    _ = ∑ i : Fin 7, (mass i : ℂ)/7 *
        (Real.sqrt (node i) : ℂ)^(p+q) *
        (∑ t : Fin 7, root ^ (t.val*p) * (starRingEnd ℂ) (root ^ (t.val*q))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [massC,sample,mul_pow,map_mul,map_pow,Complex.conj_ofReal,← pow_mul,pow_add]
      ring
    _ = _ := by
      rw [phase]
      by_cases h : p=q
      · subst q
        rw [if_pos rfl,if_pos rfl]
        have W (i : Fin 7) : (mass i : ℂ)/7 * (Real.sqrt (node i) : ℂ)^(p+p) * 7 =
            ((mass i * node i^p : ℝ) : ℂ) := by
          rw [← two_mul, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (node_nonneg i)]
          push_cast
          ring
        calc
          _ = ∑ i : Fin 7, ((mass i * node i^p : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ => W i
          _ = _ := by rw [← Complex.ofReal_sum, factorial_moment p hp, Complex.ofReal_natCast]
      · simp [h]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def moment (p q : κ → ℕ) : ℂ :=
  ∑ w : κ → Sample, (∏ j, massC (w j) * sample (w j)^(p j) *
    (starRingEnd ℂ) (sample (w j))^(q j))

theorem independent_mixed (p q : κ → ℕ) (hp : ∀ j, p j≤6) (hq : ∀ j, q j≤6) :
    moment p q = if p=q then ∏ j, ((p j).factorial : ℂ) else 0 := by
  classical
  rw [moment,← Fintype.prod_sum (fun (j : κ) (w : Sample) =>
    massC w * sample w^(p j) * (starRingEnd ℂ) (sample w)^(q j))]
  have H (j : κ) := scalar_mixed (p j) (q j) (hp j) (hq j)
  simp_rw [H]
  by_cases h : p=q
  · subst q
    simp
  · rw [if_neg h]
    obtain ⟨j,hj⟩ : ∃ j, p j≠q j := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

#print axioms scalar_mixed
#print axioms independent_mixed
end
end OSP.MarcusFiniteGaussian
