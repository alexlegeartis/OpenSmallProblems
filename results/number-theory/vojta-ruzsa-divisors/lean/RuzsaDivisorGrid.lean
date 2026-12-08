import RuzsaArithmetic
import Mathlib.NumberTheory.Divisors
namespace OSP.Ruzsa
open scoped BigOperators
open Finset

noncomputable def intervalDivisors (n : ℕ) (x e : ℝ) : Finset ℕ := by
  classical
  exact n.divisors.filter (fun d : ℕ => x≤(d:ℝ) ∧ (d:ℝ)≤x*(1+(n:ℝ)^(-e)))

lemma interval_mem (n : ℕ) (x e : ℝ) (d : ℕ) :
    d∈intervalDivisors n x e ↔ d∣n ∧ n≠0 ∧ x≤(d:ℝ) ∧ (d:ℝ)≤x*(1+(n:ℝ)^(-e)) := by
  classical
  simp only [intervalDivisors,mem_filter,Nat.mem_divisors,and_assoc]

lemma interval_small (n : ℕ) (x e : ℝ) (hn : 0<n) :
    (intervalDivisors n x e).card ≤ n := by
  let B := Finset.Icc 1 n
  have hh : intervalDivisors n x e ⊆ B := by
    intro d hd
    rw [interval_mem] at hd
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.pos_of_dvd_of_pos hd.1 hn,Nat.le_of_dvd hn hd.1⟩
  exact (Finset.card_le_card hh).trans (by simp [B])

def ratios (A : Finset ℕ) (a : ℕ) : Finset ℚ :=
    (A.erase a).image (fun b : ℕ=>(b:ℚ)/(a:ℚ))

lemma ratios_card (A : Finset ℕ) (a : ℕ) (ha : a∈A) (hapos : 0<a) :
    (ratios A a).card+1=A.card := by
  have hne : (a:ℚ)≠0 := by exact_mod_cast hapos.ne'
  have hinj : Set.InjOn (fun b : ℕ=>(b:ℚ)/(a:ℚ)) (A.erase a : Set ℕ) := by
    intro u _ v _ h
    exact_mod_cast (div_left_inj' hne).1 h
  rw [ratios,Finset.card_image_of_injOn hinj,Finset.card_erase_of_mem ha]
  have hh : 0<A.card := Finset.card_pos.mpr ⟨a,ha⟩
  omega

theorem ratio_entry {n : ℕ} {x e : ℝ} (hn : 0<n) {a : ℕ}
    (ha : a∈intervalDivisors n x e) (hmin : ∀ b∈intervalDivisors n x e, a≤b)
    (z : ℚ) (hz : z∈ratios (intervalDivisors n x e) a) :
    ∃ u v : ℕ, 0<v ∧ v<u ∧ Nat.Coprime u v ∧ u∣n ∧ v∣n ∧
      ((u:ℚ)/(v:ℚ)=z) ∧ ((u-v:ℕ):ℝ)≤(u:ℝ)*(n:ℝ)^(-e) := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hbne,hbA⟩ := Finset.mem_erase.mp hb
  have hab : a<b := lt_of_le_of_ne (hmin b hbA) (Ne.symm hbne)
  obtain ⟨had,_,hax,_⟩ := (interval_mem n x e a).1 ha
  obtain ⟨hbd,_,hbx,hbmax⟩ := (interval_mem n x e b).1 hbA
  have hclose : (b:ℝ)-a ≤ (b:ℝ)*(n:ℝ)^(-e) := by
    have ee := mul_le_mul_of_nonneg_right hbx (show 0≤(n:ℝ)^(-e) by positivity)
    nlinarith only [ee,hbmax,hax]
  exact reduced_pair n a b hn (Nat.pos_of_dvd_of_pos had hn) hab had hbd e hclose

theorem exists_log_threshold (α C : ℝ) (ha : 0<α) :
    ∃ N : ℕ, ∀ n : ℕ, N<n → C<α*Real.log n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (C/α))
  refine ⟨N,fun n hn => ?_⟩
  have hh : Real.exp (C/α)<(n:ℝ) := hN.trans (by exact_mod_cast hn)
  have hh' := Real.log_lt_log (Real.exp_pos _) hh
  rw [Real.log_exp] at hh'
  have := (div_lt_iff₀ ha).1 hh'
  nlinarith only [this]

#print axioms ratio_entry
end OSP.Ruzsa
