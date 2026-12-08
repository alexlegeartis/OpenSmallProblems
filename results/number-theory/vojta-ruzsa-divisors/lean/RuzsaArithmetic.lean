import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
namespace OSP.Ruzsa
open scoped BigOperators

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
def tupleProduct {m : ℕ} (u v : Fin m→ℕ) : ℕ := ∏ i, u i * v i * (u i - v i)

lemma reduced_pair (n a b : ℕ) (hn : 0<n) (ha : 0<a) (hab : a<b)
    (hd₁ : a∣n) (hd₂ : b∣n) (e : ℝ)
    (hclose : (b:ℝ)-a ≤ (b:ℝ)*(n:ℝ)^(-e)) :
    ∃ u v : ℕ, 0<v ∧ v<u ∧ Nat.Coprime u v ∧ u∣n ∧ v∣n ∧
      ((u:ℚ)/(v:ℚ) = (b:ℚ)/(a:ℚ)) ∧
      ((u-v:ℕ):ℝ) ≤ (u:ℝ)*(n:ℝ)^(-e) := by
  let g := Nat.gcd b a
  let u := b/g
  let v := a/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ ha
  have hb : b=u*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left b a)).symm
  have ha' : a=v*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right b a)).symm
  have hv : 0<v := by
    by_contra! h
    have he : v=0 := Nat.eq_zero_of_le_zero h
    rw [ha',he,zero_mul] at ha
    exact (Nat.lt_irrefl 0) ha
  have huv : v<u := by
    apply (Nat.mul_lt_mul_right hg).1
    rw [←hb,←ha']
    exact hab
  have huD : u∣n := (show u∣b from ⟨g,hb⟩).trans hd₂
  have hvD : v∣n := (show v∣a from ⟨g,ha'⟩).trans hd₁
  refine ⟨u,v,hv,huv,Nat.coprime_div_gcd_div_gcd hg,huD,hvD,?_,?_⟩
  · have h1 : (a:ℚ)=(v:ℚ)*g := by exact_mod_cast ha'
    have h2 : (b:ℚ)=(u:ℚ)*g := by exact_mod_cast hb
    rw [h1,h2]
    field_simp
  · have h1 : (a:ℝ)=(v:ℝ)*g := by exact_mod_cast ha'
    have h2 : (b:ℝ)=(u:ℝ)*g := by exact_mod_cast hb
    have h3 : ((u-v:ℕ):ℝ)=(u:ℝ)-v := Nat.cast_sub huv.le
    rw [h1,h2] at hclose
    rw [h3]
    apply (mul_le_mul_iff_right₀ (show 0<(g:ℝ) by exact_mod_cast hg)).1
    nlinarith only [hclose]

lemma radical_budget {m n : ℕ} (hn : 0<n) (u v : Fin m→ℕ)
    (hv : ∀ i,0<v i) (huv : ∀ i,v i<u i)
    (hun : ∀ i,u i∣n) (hvn : ∀ i,v i∣n) :
    rad (tupleProduct u v) ∣ n * (∏ i : Fin m,(u i-v i)) := by
  have hp0 : tupleProduct u v ≠ 0 := by
    unfold tupleProduct
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero ((hv i).trans (huv i)).ne' (hv i).ne') (Nat.sub_ne_zero_of_lt (huv i)))
  have hq0 : (n * (∏ i : Fin m,(u i-v i))) ≠ 0 :=
    mul_ne_zero hn.ne' (Finset.prod_ne_zero_iff.2 fun i _=>Nat.sub_ne_zero_of_lt (huv i))
  have hsub : (tupleProduct u v).primeFactors ⊆ (n * (∏ i : Fin m,(u i-v i))).primeFactors := by
    intro p hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hprime,?_,hq0⟩
    obtain ⟨i,_,hi⟩ := ((hprime.prime.dvd_finsetProd_iff _).mp hd)
    rcases hprime.dvd_mul.mp hi with h|h
    · rcases hprime.dvd_mul.mp h with h|h
      · exact (h.trans (hun i)).trans (dvd_mul_right n _)
      · exact (h.trans (hvn i)).trans (dvd_mul_right n _)
    · exact (h.trans (Finset.dvd_prod_of_mem (fun j : Fin m => u j-v j) (Finset.mem_univ i))).trans (dvd_mul_left _ n)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)

lemma log_radical_budget {m n : ℕ} (hn : 0<n) (u v : Fin m→ℕ)
    (hv : ∀ i,0<v i) (huv : ∀ i,v i<u i) (hun : ∀ i,u i∣n)
    (hvn : ∀ i,v i∣n) (e : ℝ)
    (hclose : ∀ i,((u i-v i:ℕ):ℝ) ≤ (u i:ℝ)*(n:ℝ)^(-e)) :
    Real.log (rad (tupleProduct u v)) ≤
      (∑ i,Real.log (u i)) + (1-(m:ℝ)*e)*Real.log n := by
  have hpos (i : Fin m) : 0 < u i-v i := Nat.sub_pos_of_lt (huv i)
  have hpp (i : Fin m) : 0 < u i := (hv i).trans (huv i)
  have hmul : 0 < n * (∏ i : Fin m,(u i-v i)) :=
    Nat.mul_pos hn (Finset.prod_pos fun i _=>hpos i)
  have hrad : 0 < rad (tupleProduct u v) := by
    unfold rad
    exact Finset.prod_pos (fun p h => (Nat.prime_of_mem_primeFactors h).pos)
  have h1 := Nat.le_of_dvd hmul (radical_budget hn u v hv huv hun hvn)
  have hlog := Real.log_le_log (show 0<(rad (tupleProduct u v):ℝ) by exact_mod_cast hrad)
    (show (rad (tupleProduct u v):ℝ)≤((n*(∏ i : Fin m,(u i-v i)):ℕ):ℝ) by exact_mod_cast h1)
  push_cast at hlog
  rw [Real.log_mul (by positivity) (by exact Finset.prod_ne_zero_iff.2 (fun i _=>by exact_mod_cast (hpos i).ne')),
    Real.log_prod (fun i _=>by exact_mod_cast (hpos i).ne')] at hlog
  have H (i : Fin m) : Real.log ((u i-v i:ℕ):ℝ) ≤ Real.log (u i) + (-e)*Real.log n := by
    have := Real.log_le_log (show 0<((u i-v i:ℕ):ℝ) by exact_mod_cast hpos i) (hclose i)
    rwa [Real.log_mul (by exact_mod_cast (hpp i).ne') (by positivity), Real.log_rpow (by positivity)] at this
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => H i)
  rw [Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  nlinarith only [hlog,hh]

#print axioms reduced_pair
#print axioms log_radical_budget
end OSP.Ruzsa

namespace OSP.Ruzsa
open scoped BigOperators

theorem height_contradiction {m n : ℕ} (hn : 0<n) (u v : Fin m→ℕ)
    (hv : ∀ i,0<v i) (huv : ∀ i,v i<u i) (hun : ∀ i,u i∣n)
    (hvn : ∀ i,v i∣n) (e C : ℝ) (he : 0<e)
    (hclose : ∀ i,((u i-v i:ℕ):ℝ) ≤ (u i:ℝ)*(n:ℝ)^(-e))
    (hlarge : C < ((m:ℝ)*e/2-1)*Real.log n) :
    ¬ (1-e/2)*(∑ i,Real.log (u i)) ≤ Real.log (rad (tupleProduct u v))+C := by
  intro h
  have H (i : Fin m) : Real.log (u i) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (hv i).trans (huv i))
      (by exact_mod_cast Nat.le_of_dvd hn (hun i))
  have H' : (∑ i,Real.log (u i)) ≤ (m:ℝ)*Real.log n := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>H i)
  have HR := log_radical_budget hn u v hv huv hun hvn e hclose
  have hh := mul_le_mul_of_nonneg_left H' (show 0≤e/2 by positivity)
  nlinarith only [h,HR,hh,hlarge]

#print axioms height_contradiction
end OSP.Ruzsa
