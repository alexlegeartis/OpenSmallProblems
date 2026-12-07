import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
open scoped BigOperators
open Filter Topology
/- Borwein–Loring, Math. Comp. 54 (1990), p. 391: periodic star-binary tails.
   OSP star-binary-periodicity: exact arithmetic after clearing denominators.
   The series evaluation and the multiplicative-order input are separate. -/
namespace OSP.StarBinary

def EuclidPrime (p : Nat) : Prop := 1 < p ∧ ∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b

private theorem cancel_power {p c q : Nat} (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (j : Nat) (h : p^j ∣ q*c) : p^j ∣ q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    have hpq : p ∣ q := by
      have hm : p ∣ p^(j+1) := ⟨p^j, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      exact (hp.2 q c (Nat.dvd_trans hm h)).resolve_right hc
    obtain ⟨v,hv⟩ := hpq
    obtain ⟨w,hw⟩ := h
    have he : p*(v*c) = p*(p^j*w) := by
      rw [hv, Nat.pow_succ] at hw
      calc
        p*(v*c) = (p*v)*c := by ac_rfl
        _ = p^j*p*w := hw
        _ = p*(p^j*w) := by ac_rfl
    have hh : v*c = p^j*w := Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) he
    obtain ⟨z,hz⟩ := ih ⟨w,hh⟩
    refine ⟨z, ?_⟩
    rw [hv,hz,Nat.pow_succ]
    ac_rfl

/-- The arithmetic cancellation step for the periodic-tail formula.

Inputs: a common denominator Q for the dyadic prefix and outer scaling (Q = 2^N
in the note); D = 2^L-1 in the application, factored here as p^(t+1+s)*d;
L*A = p^t*c with p ∤ c. The analytic input is entered as its cross-multiplied
integer identity, valid also without assuming v/q is reduced. -/
theorem denominator_power {p t s c d Q P N A B L D v q : Nat}
    (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (hD : D = p^(t+1+s)*d) (hLA : L*A = p^t*c)
    (hrep : q*(D*D*P + D*(N*A+B) + L*A) = v*(Q*D*D)) :
    p^(t+2+2*s) ∣ q := by
  let E := p^(1+s)*d
  let T := E*(D*P + (N*A+B)) + c
  have hDE : D = p^t*E := by
    unfold E
    rw [hD, show t+1+s = t+(1+s) by omega, Nat.pow_add, Nat.mul_assoc]
  have he : p ∣ E := by
    unfold E
    refine ⟨p^s*d, ?_⟩
    rw [show 1+s = s+1 by omega, Nat.pow_succ]
    ac_rfl
  have hET : p ∣ E*(D*P + (N*A+B)) := by
    obtain ⟨z,hz⟩ := he
    exact ⟨z*(D*P+(N*A+B)), by rw [hz]; ac_rfl⟩
  have hT : ¬ p ∣ T := by
    intro h
    exact hc ((Nat.dvd_add_iff_right hET).2 h)
  have hNum : D*D*P + D*(N*A+B) + L*A = p^t*T := by
    unfold T
    rw [hLA, Nat.mul_add (p^t), ← Nat.mul_assoc (p^t) E, ← hDE, Nat.mul_add D (D*P)]
    ac_rfl
  have hPow : p^t*p^(t+2+2*s) = p^(t+1+s)*p^(t+1+s) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1 <;> omega
  have hDen : v*(Q*D*D) = p^t*(p^(t+2+2*s)*(v*Q*d*d)) := by
    rw [hD, ← Nat.mul_assoc (p^t), hPow]
    ac_rfl
  have hEq : p^t*(q*T) = p^t*(p^(t+2+2*s)*(v*Q*d*d)) := by
    rw [← hDen, ← hrep, hNum]
    ac_rfl
  have hpos : 0 < p^t := Nat.pow_pos (by have := hp.1; omega)
  exact cancel_power hp hT _ ⟨_,Nat.eq_of_mul_eq_mul_left hpos hEq⟩

theorem denominator_square {p t s c d Q P N A B L D v q : Nat}
    (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (hD : D = p^(t+1+s)*d) (hLA : L*A = p^t*c)
    (hrep : q*(D*D*P + D*(N*A+B) + L*A) = v*(Q*D*D)) : p^2 ∣ q := by
  have hsmall : p^2 ∣ p^(t+2+2*s) :=
    ⟨p^(t+2*s), by rw [← Nat.pow_add]; congr 1 <;> omega⟩
  exact Nat.dvd_trans hsmall (denominator_power hp hc hD hLA hrep)

/-- Given the two typed inputs supplied by the periodic-series computation and
the largest-prime order argument, the exact integer formula cannot equal 1/3.
No appeal to uniqueness of its expansion is needed. -/
theorem not_one_third_of_period_data {p t s c d Q P N A B L D : Nat}
    (hp : EuclidPrime p) (hc : ¬ p ∣ c)
    (hD : D = p^(t+1+s)*d) (hLA : L*A = p^t*c) :
    3*(D*D*P + D*(N*A+B) + L*A) ≠ Q*D*D := by
  intro h
  have hh : 1*(Q*D*D) = Q*D*D := Nat.one_mul _
  have hsq := denominator_square hp hc hD hLA (h.trans hh.symm)
  have hle : p^2 ≤ 3 := Nat.le_of_dvd (by decide) hsq
  have hge : 2^2 ≤ p^2 := Nat.pow_le_pow_left (by have := hp.1; omega) 2
  omega

end OSP.StarBinary
#print axioms OSP.StarBinary.denominator_power
#print axioms OSP.StarBinary.denominator_square
#print axioms OSP.StarBinary.not_one_third_of_period_data

namespace OSP.StarBinary

/-- The order-theoretic input is the strict bound ell < e, where e is the
valuation of the reduced ordinary-binary denominator and ell that of the
shortest period L.  This theorem checks the ensuing valuation comparison
using exact prime-power factorizations instead of a valuation library. -/
theorem square_of_order_bound {p a e ell d a0 l0 Q P N A B L D v q : Nat}
    (hp : EuclidPrime p) (hord : ell < e)
    (ha0 : ¬ p ∣ a0) (hl0 : ¬ p ∣ l0)
    (hD : D = p^(a+e)*d) (hA : A = p^a*a0) (hL : L = p^ell*l0)
    (hrep : q*(D*D*P + D*(N*A+B) + L*A) = v*(Q*D*D)) : p^2 ∣ q := by
  have hc : ¬ p ∣ l0*a0 := fun h => (hp.2 l0 a0 h).elim hl0 ha0
  have he : a+e = (a+ell)+1+(e-ell-1) := by omega
  have hD' : D = p^((a+ell)+1+(e-ell-1))*d := by rw [← he]; exact hD
  have hLA : L*A = p^(a+ell)*(l0*a0) := by rw [hL,hA,Nat.pow_add]; ac_rfl
  exact denominator_square hp hc hD' hLA hrep

end OSP.StarBinary
#print axioms OSP.StarBinary.square_of_order_bound

namespace StarBinary
noncomputable def digit (b : ℕ → Bool) (n : ℕ) : ℝ := if b n then 1 else 0
noncomputable def ordinary (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, digit b n * (1 / 2 : ℝ) ^ (n+1)
noncomputable def weighted (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (n+1 : ℝ) * digit b n * (1 / 2 : ℝ) ^ (n+1)
def tail (b : ℕ → Bool) (k : ℕ) : ℕ → Bool := fun n => b (n+k)
theorem summable_ord (b : ℕ → Bool) :
    Summable (fun n : ℕ => digit b n * (1 / 2 : ℝ) ^ (n+1)) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by unfold digit; split <;> norm_num) (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (by unfold digit; split <;> norm_num))
  simpa only [pow_succ] using
    ((hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).summable.mul_right (1/2))
theorem summable_weight (b : ℕ → Bool) :
    Summable (fun n : ℕ => (n+1 : ℝ) * digit b n * (1 / 2 : ℝ) ^ (n+1)) := by
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => (n+1 : ℝ) * (1/2 : ℝ) ^ (n+1))
    (fun (n : ℕ) => show 0 ≤ (n+1 : ℝ) * digit b n * (1/2 : ℝ) ^ (n+1) from
      mul_nonneg (mul_nonneg (by positivity) (by unfold digit; split <;> norm_num)) (by positivity))
    (fun (n : ℕ) => mul_le_mul_of_nonneg_right
      (show (n+1 : ℝ) * digit b n ≤ (n+1 : ℝ) * 1 from
        mul_le_mul_of_nonneg_left (by unfold digit; split <;> norm_num) (by positivity))
      (show 0 ≤ (1/2 : ℝ) ^ (n+1) by positivity) |>.trans_eq (by rw [mul_one])) ?_
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
  have h2 := (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).summable
  simpa only [pow_succ, add_mul, one_mul, mul_assoc] using (h1.add h2).mul_right (1/2)

theorem ordinary_split (b : ℕ → Bool) (k : ℕ) :
    ordinary b =
      (∑ n ∈ Finset.range k, digit b n * (1/2 : ℝ) ^ (n+1)) +
      (1/2 : ℝ)^k * ordinary (tail b k) := by
  rw [ordinary, ← (summable_ord b).sum_add_tsum_nat_add k]
  congr 1
  rw [ordinary, ← tsum_mul_left]
  congr 1
  funext n
  unfold digit tail
  rw [show n+k+1 = k+(n+1) by omega, pow_add]
  ring

theorem weighted_split (b : ℕ → Bool) (k : ℕ) :
    weighted b =
      (∑ n ∈ Finset.range k, (n+1 : ℝ) * digit b n * (1/2 : ℝ) ^ (n+1)) +
      (1/2 : ℝ)^k * (weighted (tail b k) + k * ordinary (tail b k)) := by
  rw [weighted, ← (summable_weight b).sum_add_tsum_nat_add k]
  congr 1
  rw [weighted, ordinary, ← tsum_mul_left, ← (summable_weight (tail b k)).tsum_add
    ((summable_ord (tail b k)).mul_left (k : ℝ)), ← tsum_mul_left]
  congr 1
  funext n
  unfold digit tail
  rw [show n+k+1 = k+(n+1) by omega, pow_add]
  push_cast
  ring
#print axioms ordinary_split
#print axioms weighted_split

def bitN (b : ℕ → Bool) (n : ℕ) : ℕ := if b n then 1 else 0
def pref (b : ℕ → Bool) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * pref b w k + w k * bitN b k

theorem pref_cast (b : ℕ → Bool) (w : ℕ → ℕ) (k : ℕ) :
    (pref b w k : ℝ) * (1/2 : ℝ)^k =
      ∑ n ∈ Finset.range k, (w n : ℝ) * digit b n * (1/2 : ℝ)^(n+1) := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    rw [pref, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Finset.sum_range_succ, ← ih]
    have hd : (bitN b k : ℝ) = digit b k := by unfold bitN digit; split <;> norm_num
    rw [hd, pow_succ]
    push_cast
    ring

def period (b : ℕ → Bool) (k : ℕ) : Prop := tail b k = b
def eventuallyPeriodic (b : ℕ → Bool) : Prop := ∃ N L, 0 < L ∧ period (tail b N) L

theorem ordinary_period (b : ℕ → Bool) (L : ℕ) (hL : 0 < L) (h : period b L) :
    ordinary b = (pref b (fun _ => 1) L : ℝ) / (2^L - 1) := by
  have hs := ordinary_split b L
  rw [show tail b L = b from h] at hs
  have hp := pref_cast b (fun _ => 1) L
  simp only [Nat.cast_one, one_mul] at hp
  rw [← hp] at hs
  have ht : (1/2 : ℝ)^L = (2^L)⁻¹ := by rw [one_div, inv_pow]
  rw [ht] at hs
  have hh : (2:ℝ)^L > 1 := one_lt_pow₀ (by norm_num) (by omega)
  have hz : (2:ℝ)^L ≠ 0 := by positivity
  field_simp [hz] at hs
  apply (eq_div_iff (by linarith : (2:ℝ)^L-1 ≠ 0)).2
  linarith

theorem weighted_period (b : ℕ → Bool) (L : ℕ) (hL : 0 < L) (h : period b L) :
    weighted b = (pref b (· + 1) L : ℝ) / (2^L - 1) +
      L * (pref b (fun _ => 1) L : ℝ) / (2^L - 1)^2 := by
  have hs := weighted_split b L
  rw [show tail b L = b from h, ordinary_period b L hL h] at hs
  have hp := pref_cast b (· + 1) L
  simp only [Nat.cast_add, Nat.cast_one] at hp
  rw [← hp] at hs
  have ht : (1/2 : ℝ)^L = (2^L)⁻¹ := by rw [one_div, inv_pow]
  rw [ht] at hs
  have hh : (2:ℝ)^L > 1 := one_lt_pow₀ (by norm_num) (by omega)
  have hz : (2:ℝ)^L ≠ 0 := by positivity
  have hne : (2:ℝ)^L-1 ≠ 0 := by linarith
  field_simp [hz,hne] at hs ⊢
  linear_combination hs

#print axioms weighted_period

theorem eventual_formula (b : ℕ → Bool) (N L : ℕ) (hL : 0 < L)
    (h : period (tail b N) L) :
    let A : ℝ := pref (tail b N) (fun _ => 1) L
    let B : ℝ := pref (tail b N) (· + 1) L
    let D : ℝ := 2^L-1
    weighted b = (1/2 : ℝ)^N *
      ((pref b (· + 1) N : ℝ) + (N*A+B)/D + (L*A)/D^2) := by
  dsimp only
  rw [weighted_split b N, weighted_period (tail b N) L hL h,
    ordinary_period (tail b N) L hL h]
  have hp := pref_cast b (· + 1) N
  simp only [Nat.cast_add, Nat.cast_one] at hp
  rw [← hp]
  ring
#print axioms eventual_formula


theorem ordinary_nonneg (b : ℕ → Bool) : 0 ≤ ordinary b := by
  unfold ordinary
  exact tsum_nonneg fun n => mul_nonneg (by unfold digit; split <;> norm_num) (by positivity)

theorem ordinary_lt_one (b : ℕ → Bool) {i : ℕ} (hi : b i = false) :
    ordinary b < 1 := by
  have hg := (hasSum_geometric_of_norm_lt_one (ξ := (1/2 : ℝ)) (by norm_num)).mul_right (1/2)
  have hs : HasSum (fun n : ℕ => (1/2 : ℝ)^(n+1)) 1 := by
    have hv : ((1 - (1/2 : ℝ))⁻¹ * (1/2)) = 1 := by norm_num
    rw [hv] at hg
    simpa only [pow_succ] using hg
  unfold ordinary
  nth_rw 2 [← hs.tsum_eq]
  apply Summable.tsum_lt_tsum_of_nonneg (i := i)
    (fun n => mul_nonneg (by unfold digit; split <;> norm_num) (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (by unfold digit; split <;> norm_num))
    _ hs.summable
  simp [digit, hi]

theorem tail_tail (b : ℕ → Bool) (i j : ℕ) : tail (tail b i) j = tail b (j+i) := by
  funext n
  simp [tail, Nat.add_assoc]

theorem tail_has_false (b : ℕ → Bool) {J i : ℕ} (hJ : 0 < J)
    (hp : period b J) (hi : b i = false) (k : ℕ) :
    ∃ n, tail b k n = false := by
  have hstep (j : ℕ) : b (j+J) = b j := congrFun hp j
  have hper (m : ℕ) : b (i+m*J) = b i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hstep, ih]
  have hle : k ≤ i+k*J := by
    have hx := Nat.mul_le_mul_left k (show 1 ≤ J by omega)
    omega
  exact ⟨i+k*J-k, by rw [tail, Nat.sub_add_cancel hle, hper, hi]⟩

theorem ordinary_scaled (b : ℕ → Bool) (k : ℕ) :
    2^k * ordinary b = (pref b (fun _ => 1) k : ℝ) + ordinary (tail b k) := by
  have hs := ordinary_split b k
  have hp := pref_cast b (fun _ => 1) k
  simp only [Nat.cast_one, one_mul] at hp
  rw [← hp] at hs
  rw [mul_comm (pref b (fun _ => 1) k : ℝ), ← mul_add, one_div, inv_pow] at hs
  rw [hs]
  have hz : (2:ℝ)^k ≠ 0 := by positivity
  field_simp

theorem same_integer_part {P Q : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < 1) (hy' : y < 1)
    (h : (P : ℝ) + x = Q + y) : P = Q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : ((P+1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast hlt
    push_cast at hh
    linarith
  · have hh : ((Q+1 : ℕ) : ℝ) ≤ P := by exact_mod_cast hgt
    push_cast at hh
    linarith

theorem ordinary_inj (b c : ℕ → Bool)
    (hb : ∀ k, ordinary (tail b k) < 1) (hc : ∀ k, ordinary (tail c k) < 1)
    (h : ordinary b = ordinary c) : b = c := by
  have hpre (k : ℕ) : pref b (fun _ => 1) k = pref c (fun _ => 1) k := by
    have hh := (ordinary_scaled b k).symm.trans
      ((congrArg ((2 : ℝ)^k * ·) h).trans (ordinary_scaled c k))
    exact same_integer_part (ordinary_nonneg _) (ordinary_nonneg _) (hb k) (hc k) hh
  funext k
  have hh := hpre (k+1)
  simp only [pref, one_mul, hpre k] at hh
  unfold bitN at hh
  cases hbk : b k <;> cases hck : c k <;> simp_all

theorem period_of_modulus (b : ℕ → Bool) {J i a d k : ℕ} (hJ : 0 < J)
    (hp : period b J) (hi : b i = false) (hd : 0 < d)
    (hy : ordinary b = (a : ℝ)/d) (hm : d ∣ 2^k-1) :
    period b k := by
  have hb (t : ℕ) : ordinary (tail b t) < 1 := by
    obtain ⟨j,hj⟩ := tail_has_false b hJ hp hi t
    exact ordinary_lt_one _ hj
  have h0 : ordinary b < 1 := by
    have ht : tail b 0 = b := by funext n; simp [tail]
    simpa only [ht] using hb 0
  obtain ⟨m,hm⟩ := hm
  have hpw : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have hh : (2:ℕ)^k = 1+d*m := by omega
  have hhR : (2:ℝ)^k = 1+(d:ℝ)*m := by exact_mod_cast hh
  have ha : (2:ℝ)^k * ordinary b = (m*a : ℕ) + ordinary b := by
    nth_rw 1 [hy]
    rw [hhR]
    push_cast
    have hd0 : (d:ℝ) ≠ 0 := by positivity
    rw [hy]
    field_simp
    <;> ring
  have he := (ordinary_scaled b k).symm.trans ha
  have heq := same_integer_part (ordinary_nonneg _) (ordinary_nonneg _) (hb k) h0 he
  have hx : ordinary (tail b k) = ordinary b := by simpa [heq] using he
  apply ordinary_inj _ _ _ hb hx
  intro t
  rw [tail_tail]
  exact hb _
#print axioms period_of_modulus


theorem factorization_totient_below {d p : ℕ} (hd : d ≠ 0)
    (hp : p ∈ d.primeFactors) (hmax : ∀ r ∈ d.primeFactors, r ≤ p) :
    d.totient.factorization p < d.factorization p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)
  let f := fun r : ℕ => r^(d.factorization r - 1) * (r-1)
  let c := ∏ r ∈ d.primeFactors.erase p, f r
  have hc : ¬ p ∣ c := by
    apply hpp.prime.not_dvd_finsetProd
    intro r hr
    have hmem := (Finset.mem_erase.mp hr).2
    have hrp : r < p := lt_of_le_of_ne (hmax r hmem) (Finset.mem_erase.mp hr).1
    have hr2 := (Nat.prime_of_mem_primeFactors hmem).two_le
    unfold f
    intro hh
    rcases (hpp.dvd_mul.mp hh) with hpow | hsub
    · have := Nat.le_of_dvd (by omega : 0 < r) (hpp.dvd_of_dvd_pow hpow)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < r-1) hsub
      omega
  have hc' : c ≠ 0 := by intro hz; exact hc (hz ▸ dvd_zero p)
  have hp2 := hpp.two_le
  have hsub : ¬ p ∣ p-1 := by
    intro hh
    have := Nat.le_of_dvd (by have := hpp.two_le; omega : 0 < p-1) hh
    omega
  have hp1 : p-1 ≠ 0 := by have := hpp.two_le; omega
  have hprod : d.totient = f p*c := by
    rw [Nat.totient_eq_prod_factorization hd]
    change (∏ r ∈ d.factorization.support, f r) = _
    rw [Nat.support_factorization, ← Finset.mul_prod_erase _ f hp]
  rw [hprod, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hpp.ne_zero) hp1) hc',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hc, add_zero]
  rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hp1, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hsub, add_zero, hpp.factorization_pow]
  simp
  omega
#print axioms factorization_totient_below


theorem formula_nat (b : ℕ → Bool) (N L v q : ℕ) (hL : 0 < L)
    (h : period (tail b N) L) (hq : 0 < q) (hx : weighted b = (v:ℝ)/q) :
    let A := pref (tail b N) (fun _ => 1) L
    let B := pref (tail b N) (· + 1) L
    let D := (2:ℕ)^L-1
    let P := pref b (· + 1) N
    q*(D*D*P + D*(N*A+B) + L*A) = v*(2^N*D*D) := by
  dsimp only
  have hf := eventual_formula b N L hL h
  dsimp only at hf
  rw [hx, one_div, inv_pow] at hf
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have hpow : 1 < (2:ℝ)^L := one_lt_pow₀ (by norm_num) (by omega)
  have hd : (2:ℝ)^L - 1 ≠ 0 := by linarith
  have hpowN : 1 ≤ (2:ℕ)^L := Nat.one_le_pow _ _ (by decide)
  have hbase : (2:ℝ)^N ≠ 0 := by positivity
  field_simp [hq0, hd, hbase] at hf
  apply Nat.cast_injective (R := ℝ)
  push_cast [Nat.cast_sub hpowN]
  linear_combination -hf

theorem dyadic_of_period_one (b : ℕ → Bool) (N : ℕ) (h : period (tail b N) 1) :
    ∃ t : ℕ, weighted b = (t : ℝ)/(2:ℝ)^N := by
  refine ⟨pref b (· + 1) N + (N+1) * pref (tail b N) (fun _ => 1) 1 +
    pref (tail b N) (· + 1) 1, ?_⟩
  have hf := eventual_formula b N 1 (by decide) h
  dsimp only at hf
  norm_num at hf
  rw [hf, one_div, inv_pow]
  push_cast
  ring

#print axioms formula_nat
#print axioms dyadic_of_period_one


/-- From the actual real series: either dyadic or every fraction representing it
has an odd prime square in the denominator.  Neither reducedness nor the
choice of a canonical digit sequence is required. -/
theorem denominator_obstruction (b : ℕ → Bool) (v q : ℕ) (hq : 0 < q)
    (hx : weighted b = (v : ℝ)/q) (hp : eventuallyPeriodic b) :
    (∃ t n : ℕ, weighted b = (t : ℝ)/(2:ℝ)^n) ∨
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ q := by
  obtain ⟨N,J,hJ,hper⟩ := hp
  let c := tail b N
  change period c J at hper
  by_cases hfalse : ∃ i, c i = false
  · obtain ⟨i,hi⟩ := hfalse
    let A := pref c (fun _ => 1) J
    let D := (2:ℕ)^J-1
    have hpow : 1 < (2:ℕ)^J := one_lt_pow' (by decide) (by omega)
    have hD : 0 < D := by unfold D; omega
    let g := A.gcd D
    let a := A/g
    let d := D/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hD
    have hAdiv : a*g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hDdiv : d*g = D := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hd : 0 < d := by
      exact Nat.pos_of_ne_zero fun hz => hD.ne' (by rw [hz, zero_mul] at hDdiv; exact hDdiv.symm)
    have had : a.Coprime d := Nat.coprime_div_gcd_div_gcd hg
    have hya : ordinary c = (a:ℝ)/d := by
      have hs := ordinary_period c J hJ hper
      change ordinary c = (A:ℝ) / ((2:ℝ)^J-1) at hs
      have hDc : ((D:ℕ):ℝ) = (2:ℝ)^J-1 := by unfold D; push_cast [hpow.le]; rfl
      rw [← hDc, ← hAdiv, ← hDdiv] at hs
      push_cast at hs
      have hz : (g:ℝ) ≠ 0 := by positivity
      rw [mul_div_mul_right _ _ hz] at hs
      exact hs
    by_cases hd1 : d = 1
    · left
      obtain ⟨t,ht⟩ := dyadic_of_period_one b N
        (period_of_modulus c hJ hper hi hd hya (by simp [hd1]))
      exact ⟨t,N,ht⟩
    right
    have h2D : ¬ 2 ∣ D := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
      unfold D
      rw [pow_succ]
      have hpos : 0 < (2:ℕ)^j := by positivity
      omega
    have h2d : ¬ 2 ∣ d := fun h => h2D (hDdiv ▸ dvd_mul_of_dvd_left h g)
    let L := d.totient
    have hL : 0 < L := Nat.totient_pos.mpr hd
    have hmod : d ∣ (2:ℕ)^L-1 :=
      (Nat.ModEq.pow_totient (Nat.prime_two.coprime_iff_not_dvd.mpr h2d)).symm.dvd'
    have hperiod := period_of_modulus c hJ hper hi hd hya hmod
    let D' := (2:ℕ)^L-1
    let A' := pref c (fun _ => 1) L
    let M := D'/d
    have hpow' : 1 < (2:ℕ)^L := one_lt_pow' (by decide) (by omega)
    have hD' : 0 < D' := by unfold D'; omega
    have hM : M*d = D' := Nat.div_mul_cancel hmod
    have hM0 : M ≠ 0 := by intro hz; simp [hz] at hM; omega
    have hAM : A' = a*M := by
      have hy' := ordinary_period c L hL hperiod
      change ordinary c = (A':ℝ) / ((2:ℝ)^L-1) at hy'
      have hDc : ((D':ℕ):ℝ) = (2:ℝ)^L-1 := by unfold D'; push_cast [hpow'.le]; rfl
      rw [hya, ← hDc, ← hM] at hy'
      push_cast at hy'
      have hmR : (M:ℝ) ≠ 0 := by exact_mod_cast hM0
      have hdR : (d:ℝ) ≠ 0 := by positivity
      field_simp at hy'
      exact_mod_cast hy'.symm
    have hnon : d.primeFactors.Nonempty := by
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd1
      exact ⟨r,hr.mem_primeFactors hrd hd.ne'⟩
    let p := d.primeFactors.max' hnon
    have hpm : p ∈ d.primeFactors := Finset.max'_mem .. 
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hpa : ¬ p ∣ a := by
      intro h
      have hh : p ∣ a.gcd d := Nat.dvd_gcd h hpd
      rw [show a.gcd d = 1 from had] at hh
      exact hpp.not_dvd_one hh
    let e := d.factorization p
    let ell := L.factorization p
    let f := M.factorization p
    have horder : ell < e := factorization_totient_below hd.ne' hpm (fun r hr => Finset.le_max' _ _ hr)
    let d0 := d / p^e
    let m0 := M / p^f
    let l0 := L / p^ell
    have hdf : d = p^e*d0 := (Nat.ordProj_mul_ordCompl_eq_self d p).symm
    have hmf : M = p^f*m0 := (Nat.ordProj_mul_ordCompl_eq_self M p).symm
    have hlf : L = p^ell*l0 := (Nat.ordProj_mul_ordCompl_eq_self L p).symm
    have h0 : ¬ p ∣ a*m0 := by
      intro hh
      exact (hpp.dvd_mul.mp hh).elim hpa (Nat.not_dvd_ordCompl hpp hM0)
    have hl0 : ¬ p ∣ l0 := Nat.not_dvd_ordCompl hpp hL.ne'
    have hDf : D' = p^(f+e) * (m0*d0) := by
      rw [← hM]
      conv_lhs => rw [hmf,hdf]
      rw [pow_add]
      ac_rfl
    have hAf : A' = p^f * (a*m0) := by
      rw [hAM]
      conv_lhs => rw [hmf]
      ac_rfl
    have hr := formula_nat b N L v q hL hperiod hq hx
    dsimp only at hr
    change q*(D'*D'*(pref b (· + 1) N) +
      D'*(N*A'+pref c (· + 1) L) + L*A') = v*(2^N*D'*D') at hr
    exact ⟨p,hpp,fun h => h2d (h ▸ hpd),
      OSP.StarBinary.square_of_order_bound
        ⟨hpp.two_le, fun _ _ => hpp.dvd_mul.mp⟩ horder h0 hl0 hDf hAf hlf hr⟩
  · left
    have hall : ∀ j, c j = true := by
      intro j
      cases hh : c j
      · exact (hfalse ⟨j,hh⟩).elim
      · rfl
    have hh : tail c 1 = c := by
      funext j
      simp [tail,hall]
    obtain ⟨t,ht⟩ := dyadic_of_period_one b N hh
    exact ⟨t,N,ht⟩

theorem one_third_no_period (b : ℕ → Bool) (hx : weighted b = (1:ℝ)/3) :
    ¬ eventuallyPeriodic b := by
  intro hp
  obtain ⟨t,n,ht⟩ | ⟨p,hp,_,hsq⟩ :=
    denominator_obstruction b 1 3 (by decide) (by simpa using hx) hp
  · rw [hx] at ht
    have hn : (2:ℝ)^n ≠ 0 := by positivity
    field_simp at ht
    have hh : (2:ℕ)^n = 3*t := by exact_mod_cast ht
    have hdvd : 3 ∣ (2:ℕ)^n := ⟨t,hh⟩
    exact (by decide : ¬ 3 ∣ (2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd)
  · have hle := Nat.le_of_dvd (by decide : 0 < 3) hsq
    have hge := Nat.pow_le_pow_left hp.two_le 2
    omega
#print axioms denominator_obstruction
#print axioms one_third_no_period


noncomputable def mass (n : ℕ) : ℝ := (n+1 : ℝ) * (1/2 : ℝ)^(n+1)
noncomputable def room (n : ℕ) : ℝ := (n+2 : ℝ) * (1/2 : ℝ)^n
noncomputable def rem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => if mass n ≤ rem x n then rem x n - mass n else rem x n

noncomputable def takeBit (x : ℝ) (n : ℕ) : Bool := decide (mass n ≤ rem x n)

theorem room_identity (n : ℕ) : room n = room (n+1) + mass n := by
  unfold room mass
  simp only [pow_succ, Nat.cast_add, Nat.cast_one]
  ring
theorem mass_le_room (n : ℕ) : mass n ≤ room (n+1) := by
  unfold mass room
  push_cast
  gcongr <;> norm_num
theorem rem_bounds {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) (n : ℕ) :
    0 ≤ rem x n ∧ rem x n ≤ room n := by
  induction n with
  | zero => simpa [room,rem] using And.intro h0 h2
  | succ n ih =>
    rw [rem]
    split_ifs with h
    · constructor
      · linarith
      · have := room_identity n
        linarith [ih.2]
    · exact ⟨ih.1, (lt_of_not_ge h).le.trans (mass_le_room n)⟩

theorem rem_prefix (x : ℝ) (n : ℕ) :
    rem x n = x - ∑ i ∈ Finset.range n, (i+1 : ℝ) * digit (takeBit x) i * (1/2 : ℝ)^(i+1) := by
  induction n with
  | zero => simp [rem]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih, rem]
    by_cases h : mass n ≤ rem x n
    · have hd : digit (takeBit x) n = 1 := by simp [digit,takeBit,h]
      rw [if_pos h, hd, mul_one]
      rfl
    · simp [h,digit,takeBit]

theorem room_vanishes : Filter.Tendsto room Filter.atTop (nhds 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  have hh := h1.add (h2.const_mul (2:ℝ))
  have he : room = fun n : ℕ => (n:ℝ)*(1/2 : ℝ)^n + 2*(1/2 : ℝ)^n := by
    funext n; unfold room; ring
  rw [he]
  simpa only [mul_zero, add_zero] using hh

/-- The preliminary assertion of the note: every real number in [0,2] is
represented by an actual star-binary stream. -/
theorem every_in_interval_has_expansion {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    ∃ b : ℕ → Bool, weighted b = x := by
  refine ⟨takeBit x, ?_⟩
  have hzero : Filter.Tendsto (rem x) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds room_vanishes
      (fun n => (rem_bounds h0 h2 n).1) (fun n => (rem_bounds h0 h2 n).2)
  have hp : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      (i+1 : ℝ) * digit (takeBit x) i * (1/2 : ℝ)^(i+1)) Filter.atTop (nhds x) := by
    have he (n : ℕ) : (∑ i ∈ Finset.range n,
        (i+1 : ℝ) * digit (takeBit x) i * (1/2 : ℝ)^(i+1)) = x - rem x n := by
      rw [rem_prefix]; ring
    simp only [he]
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  exact tendsto_nhds_unique (summable_weight (takeBit x)).hasSum.tendsto_sum_nat hp

theorem one_third_has_only_aperiodic_expansions :
    (∃ b : ℕ → Bool, weighted b = (1:ℝ)/3) ∧
    ∀ b : ℕ → Bool, weighted b = (1:ℝ)/3 → ¬ eventuallyPeriodic b :=
  ⟨every_in_interval_has_expansion (by norm_num) (by norm_num), one_third_no_period⟩
#print axioms every_in_interval_has_expansion
#print axioms one_third_has_only_aperiodic_expansions

end StarBinary
