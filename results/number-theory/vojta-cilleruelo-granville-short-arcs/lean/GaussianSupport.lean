import GaussianRatios
import Mathlib.RingTheory.Radical.Basic
namespace OSP.GaussianArc
noncomputable section
open UniqueFactorizationMonoid
local notation "G" => GaussianInt

local instance : NormalizationMonoid G := (UniqueFactorizationMonoid.strongNormalizationMonoid (α := G)).toNormalizationMonoid

def gaussianRad (x : G) : G := radical x

theorem shared_support {m : ℕ} (hm : 0 < m) (n : G) (hn : n ≠ 0)
    (u v : Fin m → G) (hu : ∀ i, u i ∣ n) (hv : ∀ i, v i ∣ n)
    (hd : ∀ i, u i ≠ v i) :
    gaussianRad (∏ i, u i * v i * (u i-v i)) ∣ n * ∏ i, (u i-v i) := by
  classical
  let U := ∏ i, u i * v i
  let D := ∏ i, (u i-v i)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hd i))
  have hV : U ∣ n^(2*m) := by
    have h := Finset.prod_dvd_prod_of_dvd (s:=Finset.univ) (fun i => u i*v i) (fun _ => n*n) (fun i (_ : i ∈ Finset.univ) =>
      mul_dvd_mul (hu i) (hv i))
    simpa [U, pow_mul, pow_two] using h
  have hNP : n^(2*m)*D ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) hD
  rw [gaussianRad,Finset.prod_mul_distrib]
  change radical (U*D) ∣ n*D
  calc
    radical (U*D) ∣ radical (n^(2*m)*D) :=
      radical_dvd_radical (mul_dvd_mul_right hV D) hNP
    _ ∣ radical (n^(2*m)) * radical D := radical_mul_dvd
    _ ∣ n*D := by
      rw [radical_pow n (by omega : 2*m ≠ 0)]
      exact mul_dvd_mul radical_dvd_self radical_dvd_self

theorem gaussianRad_weight (x : G) (_hx : x ≠ 0) :
    Real.log (absG (gaussianRad x)) =
      ∑ q ∈ primeFactors x, (Real.log (q.norm : ℝ))/2 := by
  classical
  unfold gaussianRad radical
  change Real.log (absG (∏ q ∈ primeFactors x, q)) = _
  rw [show absG (∏ q ∈ primeFactors x, q) = ∏ q ∈ primeFactors x, absG q by
    simp [absG, map_prod, norm_prod]]
  have hprime (q : G) (hq : q ∈ primeFactors x) : Prime q :=
    prime_of_normalized_factor _ (mem_primeFactors.mp hq)
  rw [Real.log_prod (fun q hq => (absG_pos (hprime q hq).ne_zero).ne')]
  apply Finset.sum_congr rfl
  intro q hq
  rw [GaussianInt.intCast_real_norm,← Complex.sq_norm,Real.log_pow]
  unfold absG
  ring

#print axioms gaussianRad_weight
#print axioms shared_support
end
end OSP.GaussianArc
