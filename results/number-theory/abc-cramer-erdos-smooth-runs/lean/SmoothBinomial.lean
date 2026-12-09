import SmoothPrimefree
import Mathlib.Data.Nat.Factorial.BigOperators
open scoped BigOperators
open Filter Topology
namespace OSP.Erdos961

/-- Largest prime divisor, with value 1 for n=1. -/
def largestFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

theorem one_le_largestFactor (n : ℕ) : 1 ≤ largestFactor n := le_max_left _ _

theorem le_largestFactor_of_dvd {p n : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    p ≤ largestFactor n := by
  exact (Finset.le_sup (f := id) (hp.mem_primeFactors hd hn)).trans (le_max_right _ _)

theorem blockProd_eq_desc {n k : ℕ} (h : k ≤ n) :
    blockProd (n-k+1) k = n.descFactorial k := by
  rw [blockProd, Nat.descFactorial_eq_prod_range]
  apply Finset.prod_bij (fun i _ => k-1-i)
  · intro i hi
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨k-1-j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have := Finset.mem_range.mp hi
    omega

theorem prime_dvd_factorial_le {p k : ℕ} (hp : p.Prime) (hd : p ∣ k.factorial) : p ≤ k := by
  induction k with
  | zero => exact (hp.not_dvd_one (by simpa using hd)).elim
  | succ k ih =>
    rw [Nat.factorial_succ, hp.dvd_mul] at hd
    rcases hd with hd | hd
    · exact Nat.le_of_dvd (Nat.succ_pos _) hd
    · exact (ih hd).trans (Nat.le_succ _)

theorem prime_survives {n k i p : ℕ} (h : k ≤ n) (hi : i < k)
    (hp : p.Prime) (hk : k < p) (hd : p ∣ n-k+1+i) : p ∣ n.choose k := by
  have h0 := dvd_trans hd (Finset.dvd_prod_of_mem
    (fun j => n-k+1+j) (Finset.mem_range.mpr hi))
  change p ∣ blockProd (n-k+1) k at h0
  rw [blockProd_eq_desc h, Nat.descFactorial_eq_factorial_mul_choose, hp.dvd_mul] at h0
  exact h0.resolve_left (fun hf => (not_le_of_gt hk) (prime_dvd_factorial_le hp hf))

theorem binomial_from_block (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C A : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hA : A < 1/C^(1/γ))
    (gaps : PrimeGapUpper γ C) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ 2*k,
      (k:ℝ) < A*(k:ℝ)^(1+1/γ) →
      min ((n-k+1:ℕ):ℝ) (A*(k:ℝ)^(1+1/γ)) ≤ (largestFactor (n.choose k):ℝ) := by
  obtain ⟨K,hK⟩ := primefree_cutoff st pnt hγ hC hA gaps
  refine ⟨K,?_⟩
  intro k hk n hn hpow
  have hkn : k ≤ n := by omega
  have hnon := (Nat.choose_pos hkn).ne'
  by_cases hp : ∃ i < k, (n-k+1+i).Prime
  · obtain ⟨i,hi,hi'⟩ := hp
    have h := prime_survives hkn hi hi' (by omega) dvd_rfl
    exact (min_le_left _ _).trans (by
      exact_mod_cast (show n-k+1 ≤ largestFactor (n.choose k) from
        (Nat.le_add_right _ _).trans (le_largestFactor_of_dvd hnon hi' h)))
  · let y := largestFactor (n.choose k)
    have hs : ∀ i < k, smooth (max k y) (n-k+1+i) := by
      intro i hi p hp' hd
      by_cases hk' : k < p
      · have h := prime_survives hkn hi hp' hk' hd
        exact (le_largestFactor_of_dvd hnon hp' h).trans (le_max_right _ _)
      · exact (show p ≤ k by omega).trans (le_max_left _ _)
    have hb := hK k hk (n-k+1) (by omega) (fun i hi hh => hp ⟨i,hi,hh⟩) (max k y) hs
    have hy : k ≤ y := by
      by_contra! hy'
      rw [max_eq_left hy'.le] at hb
      exact (not_le_of_gt hpow) hb
    rw [max_eq_right hy] at hb
    exact (min_le_right _ _).trans hb

/-- Sylvester–Schur in its usual binomial form. -/
def SylvesterSchur : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2*k ≤ n →
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k

theorem sylvester_bound (ss : SylvesterSchur) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : 2*k ≤ n) : k+1 ≤ largestFactor (n.choose k) := by
  obtain ⟨p,hp,hpk,hd⟩ := ss n k hk hkn
  exact hpk.trans_le (le_largestFactor_of_dvd (Nat.choose_pos (by omega)).ne' hp hd)

#print axioms binomial_from_block
end OSP.Erdos961

namespace OSP.Erdos961

theorem block_growth {A u v : ℝ} (hA : 0 < A) (_hv : 0 ≤ v) (huv : v < u) :
    ∃ K : ℕ, ∀ k ≥ K, 1 ≤ k ∧ (k:ℝ)^v < A*(k:ℝ)^u := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr huv)).eventually_gt_atTop (1/A))
  obtain ⟨K,hK⟩ := exists_nat_gt (max X 1)
  refine ⟨K,fun k hk => ?_⟩
  have hkR : (K:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := (le_max_right _ _).trans (hK.le.trans hkR)
  have hkX : X ≤ (k:ℝ) := (le_max_left _ _).trans (hK.le.trans hkR)
  have hkp : 0 < (k:ℝ) := by linarith
  have hh := (div_lt_iff₀ hA).mp (hX _ hkX)
  have hl := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hkp v)
  refine ⟨by exact_mod_cast hk1,?_⟩
  rw [one_mul] at hl
  rw [show (k:ℝ)^(u-v)*A*(k:ℝ)^v = A*((k:ℝ)^(u-v)*(k:ℝ)^v) by ring, ← Real.rpow_add hkp, sub_add_cancel] at hl
  simpa [mul_comm] using hl

theorem binomial_sharp (st : FixedBlockRadical) (pnt : ThetaUpper)
    {γ C A : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hA₀ : 0 < A) (hA : A < 1/C^(1/γ))
    (gaps : PrimeGapUpper γ C) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ 2*k,
      min ((n-k+1:ℕ):ℝ) (A*(k:ℝ)^(1+1/γ)) ≤ (largestFactor (n.choose k):ℝ) := by
  obtain ⟨K,hK⟩ := binomial_from_block st pnt hγ hC hA gaps
  obtain ⟨J,hJ⟩ := block_growth hA₀ (show (0:ℝ) ≤ 1 by norm_num)
    (show 1 < 1+1/γ by linarith [show 0 < 1/γ by positivity])
  refine ⟨max K J,fun k hk n hn => hK k ((le_max_left _ _).trans hk) n hn ?_⟩
  simpa using (hJ k ((le_max_right _ _).trans hk)).2

theorem erdos683 (st : FixedBlockRadical) (pnt : ThetaUpper) (ss : SylvesterSchur)
    (cramer : ∃ C : ℝ, 0 < C ∧ PrimeGapUpper 2 C) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      min ((n-k+1:ℕ):ℝ) ((k:ℝ)^(1+c)) ≤ (largestFactor (n.choose k):ℝ) := by
  obtain ⟨C,hC,hg⟩ := cramer
  let A : ℝ := (1/C^(1/(2:ℝ)))/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hAu : A < 1/C^(1/(2:ℝ)) := by dsimp [A]; linarith [show 0 < 1/C^(1/(2:ℝ)) by positivity]
  obtain ⟨K,hK⟩ := binomial_sharp st pnt (by norm_num : (0:ℝ) < 2) hC hA hAu hg
  obtain ⟨J,hJ⟩ := block_growth hA (by norm_num : (0:ℝ) ≤ 5/4) (by norm_num : (5:ℝ)/4 < 1+1/2)
  let M : ℕ := max (max K J) 2
  let m : ℝ := M
  have hm : 1 < m := by dsimp [m]; exact_mod_cast (show 1 < M from (by decide : 1 < 2).trans_le (le_max_right _ _))
  let c : ℝ := min (1/4) (Real.log (1+1/m)/Real.log m)
  have hml : 0 < Real.log m := Real.log_pos hm
  have hcl : 0 < c := by
    dsimp [c]
    apply lt_min (by norm_num)
    exact div_pos (Real.log_pos (by linarith [show (0:ℝ) < 1/m by positivity])) hml
  have hcu : c ≤ 1/4 := min_le_left _ _
  have hcm : m^c ≤ 1+1/m := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < m), ← Real.exp_log (show 0 < 1+1/m by positivity)]
    apply Real.exp_le_exp.mpr
    have h := (le_div_iff₀ hml).mp (min_le_right (1/4:ℝ) (Real.log (1+1/m)/Real.log m))
    simpa [c, mul_comm] using h
  refine ⟨c,hcl,?_⟩
  intro n k hk hkn
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hhalf : 2*k ≤ n
  · by_cases hkM : M ≤ k
    · have hkK : K ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hkM)
      have hkJ : J ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hkM)
      have hh := hK k hkK n hhalf
      apply le_trans _ hh
      apply min_le_min_left
      exact (Real.rpow_le_rpow_of_exponent_le hkr (by linarith : 1+c ≤ 5/4)).trans (hJ k hkJ).2.le
    · have hs := sylvester_bound ss hk hhalf
      have hkm : (k:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show k ≤ M by omega)
      have hcp := (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ k) hkm hcl.le).trans hcm
      apply (min_le_right _ _).trans
      refine le_trans (b := (k:ℝ)+1) ?_ (by exact_mod_cast hs)
      rw [Real.rpow_add (by linarith : (0:ℝ) < k), Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left hcp (show 0 ≤ (k:ℝ) by positivity)
      have hf : (k:ℝ)/m ≤ 1 := (div_le_iff₀ (show 0 < m by linarith)).mpr (by simpa using hkm)
      have he : (k:ℝ)*(1+1/m) = (k:ℝ)+(k:ℝ)/m := by ring
      linarith
  · by_cases he : k = n
    · subst k
      simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, Nat.choose_self]
      exact (min_le_left _ _).trans (by exact_mod_cast one_le_largestFactor 1)
    · let r := n-k
      have hr : 1 ≤ r := by omega
      have hrr : 2*r ≤ n := by omega
      have hs := sylvester_bound ss hr hrr
      change n-k+1 ≤ largestFactor (n.choose (n-k)) at hs
      rw [Nat.choose_symm hkn] at hs
      exact (min_le_left _ _).trans (by exact_mod_cast hs)

#print axioms binomial_sharp
#print axioms erdos683
end OSP.Erdos961

namespace OSP.Erdos961

/-- For large widths, the Cramér exponent permits every fixed `c < 1/2`. -/
theorem erdos683_eventual (st : FixedBlockRadical) (pnt : ThetaUpper)
    {C c : ℝ} (hC : 0 < C) (hc : c < 1/2) (gaps : PrimeGapUpper 2 C) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ 2*k,
      min ((n-k+1:ℕ):ℝ) ((k:ℝ)^(1+c)) ≤ (largestFactor (n.choose k):ℝ) := by
  let A : ℝ := (1/C^(1/(2:ℝ)))/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hAu : A < 1/C^(1/(2:ℝ)) := by dsimp [A]; linarith [show 0 < 1/C^(1/(2:ℝ)) by positivity]
  obtain ⟨K,hK⟩ := binomial_sharp st pnt (by norm_num : (0:ℝ) < 2) hC hA hAu gaps
  obtain ⟨J,hJ⟩ := block_growth hA (by linarith [le_max_right c 0] : (0:ℝ) ≤ 1+max c 0) (by
    have hc' : max c 0 < (1:ℝ)/2 := max_lt hc (by norm_num)
    linarith : 1+max c 0 < 1+1/2)
  refine ⟨max K J,fun k hk n hn => ?_⟩
  obtain ⟨h1,hb⟩ := hJ k ((le_max_right _ _).trans hk)
  have h1r : (1:ℝ) ≤ k := by exact_mod_cast h1
  exact (min_le_min_left _ ((Real.rpow_le_rpow_of_exponent_le h1r
    (add_le_add_right (le_max_left c 0) 1)).trans hb.le)).trans
    (hK k ((le_max_left _ _).trans hk) n hn)

#print axioms erdos683_eventual
end OSP.Erdos961
