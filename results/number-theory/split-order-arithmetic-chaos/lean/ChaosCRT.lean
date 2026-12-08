import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
namespace OSP.Chaos

theorem no_minus_one_mod_four (a : ℕ) : ¬ (4 ∣ a^2+1) := by
  intro h
  have hh := (Nat.mod_modEq a 4).pow 2 |>.add (Nat.ModEq.refl 1)
  have hh' : (a%4)^2+1 ≡ 0 [MOD 4] := hh.trans (Nat.modEq_zero_iff_dvd.mpr h)
  have hlt : a%4<4 := Nat.mod_lt _ (by decide)
  generalize a%4 = r at *
  interval_cases r <;> exact (by decide : ¬ _) hh'

theorem int_pow_split {p k l : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : ((p^k:ℕ):ℤ)∣x) (hy : ((p^l:ℕ):ℤ)∣y)
    (hxy : ((p^(k+l+1):ℕ):ℤ)∣x*y) :
    ((p^(k+1):ℕ):ℤ)∣x ∨ ((p^(l+1):ℕ):ℤ)∣y := by
  have hx' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hx)
  have hy' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hy)
  have hh := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hxy)
  rw [Int.natAbs_mul] at hh
  rcases Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul hp hx' hy' hh with h | h
  · exact Or.inl (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  · exact Or.inr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

theorem prime_pow_dvd_of_no_second {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hy : ¬ ((p:ℤ)∣y)) (e : ℕ) (h : ((p^e:ℕ):ℤ)∣x*y) :
    ((p^e:ℕ):ℤ)∣x := by
  induction e with
  | zero => simp
  | succ k ih =>
    have h' : ((p^k:ℕ):ℤ)∣x*y := by
      refine (Int.natCast_dvd_natCast.mpr ?_).trans h
      exact pow_dvd_pow p (by omega)
    have hh := int_pow_split (k:=k) (l:=0) hp (ih h') (show ((p^0:ℕ):ℤ)∣y by simp)
      (by simpa using h)
    exact hh.resolve_right (by simpa using hy)

theorem primepow_dvd_difference_or_sum {a z c p : ℕ} (hc : c≠0) (hp : p.Prime)
    (ha : c∣a^2+1) (hz : c∣z^2+1) :
    ((p^c.factorization p:ℕ):ℤ)∣(z:ℤ)-a ∨
    ((p^c.factorization p:ℕ):ℤ)∣(z:ℤ)+a := by
  let e := c.factorization p
  have hh : p^e ∣ c := (hp.pow_dvd_iff_le_factorization hc).mpr le_rfl
  have ha' := (Int.natCast_dvd_natCast.mpr (hh.trans ha))
  have hz' := (Int.natCast_dvd_natCast.mpr (hh.trans hz))
  push_cast at ha' hz'
  have hprod : ((p^e:ℕ):ℤ) ∣ ((z:ℤ)-a)*((z:ℤ)+a) := by
    have heq : ((z:ℤ)-a)*((z:ℤ)+a)=((z:ℤ)^2+1)-((a:ℤ)^2+1) := by ring
    rw [heq]
    push_cast
    exact dvd_sub hz' ha'
  change ((p^e:ℕ):ℤ)∣_ ∨ ((p^e:ℕ):ℤ)∣_
  by_cases he : e≤1
  · have hh : e=0 ∨ e=1 := by omega
    rcases hh with he | he
    · simp [he]
    · rw [he] at hprod ⊢
      exact int_pow_split (k:=0) (l:=0) hp (by simp) (by simp) hprod
  have hep : 2≤e := by omega
  have hpc : p∣c := by
    simpa using (pow_dvd_pow p (show 1≤e by omega)).trans hh
  have hp₂ : p≠2 := by
    intro hp2
    have h4 : 4∣c := by
      have h := (pow_dvd_pow p hep).trans hh
      rwa [hp2] at h
    exact no_minus_one_mod_four a (h4.trans ha)
  have hpa : ¬ p∣a := by
    intro hpa
    have hpa2 : p∣a^2 := dvd_pow hpa (by decide)
    have hpone : p∣1 := by
      have h := Nat.dvd_sub (hpc.trans ha) hpa2
      simpa using h
    exact hp.not_dvd_one hpone
  have hnotboth : ¬ (((p:ℤ)∣(z:ℤ)-a) ∧ ((p:ℤ)∣(z:ℤ)+a)) := by
    rintro ⟨h₁,h₂⟩
    have hj := dvd_sub h₂ h₁
    have hEq : ((z:ℤ)+a)-((z:ℤ)-a)=2*(a:ℤ) := by ring
    rw [hEq] at hj
    have hd : p∣2*a := by exact_mod_cast hj
    rcases hp.dvd_mul.mp hd with ht | ht
    · exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)
    · exact hpa ht
  by_cases H : (p:ℤ)∣(z:ℤ)+a
  · refine Or.inr (prime_pow_dvd_of_no_second hp (fun hh => hnotboth ⟨hh,H⟩) e ?_)
    rwa [mul_comm]
  · exact Or.inl (prime_pow_dvd_of_no_second hp H e hprod)

theorem dvd_of_all_primepow_int {c : ℕ} (hc : c≠0) (z : ℤ)
    (h : ∀ p ∈ c.primeFactors, ((p^c.factorization p:ℕ):ℤ)∣z) :
    (c:ℤ)∣z := by
  by_cases hz : z.natAbs = 0
  · simp only [Int.natAbs_eq_zero] at hz
    simp [hz]
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  apply (Nat.factorization_le_iff_dvd hc hz).mp
  intro p
  by_cases hp : p∈c.primeFactors
  · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact (hpr.pow_dvd_iff_le_factorization hz).mp
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (h p hp)))
  · have hzero : c.factorization p = 0 := by
      by_contra hne
      apply hp
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    simp [hzero]

theorem crt_minus_one_bound (c : ℕ) (hc : 0<c) :
    ((Finset.range c).filter (fun a => c∣a^2+1)).card ≤ 2^c.primeFactors.card := by
  classical
  let S := (Finset.range c).filter (fun a => c∣a^2+1)
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have ha' := (Finset.mem_filter.mp ha).2
    let code (x : ℕ) := c.primeFactors.filter (fun p => ((p^c.factorization p:ℕ):ℤ)∣(x:ℤ)-a)
    rw [← Finset.card_powerset]
    apply Finset.card_le_card_of_injOn code
    · intro x hx
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro z hz w hw he
      have hz' := (Finset.mem_filter.mp hz).2
      have hw' := (Finset.mem_filter.mp hw).2
      have hd : (c:ℤ)∣(z:ℤ)-w := by
        apply dvd_of_all_primepow_int hc.ne'
        intro p hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hx (y : ℕ) : p∈code y ↔ ((p^c.factorization p:ℕ):ℤ)∣(y:ℤ)-a := by simp [code,hp]
        by_cases hq : ((p^c.factorization p:ℕ):ℤ)∣(z:ℤ)-a
        · have hwq := (hx w).mp (he ▸ (hx z).mpr hq)
          have hd := dvd_sub hq hwq
          have hEq : ((z:ℤ)-a)-((w:ℤ)-a)=(z:ℤ)-w := by ring
          rwa [hEq] at hd
        · have hwq : ¬ (((p^c.factorization p:ℕ):ℤ)∣(w:ℤ)-a) := by
            intro h
            exact hq ((hx z).mp (he.symm ▸ (hx w).mpr h))
          have hZ := (primepow_dvd_difference_or_sum hc.ne' hpr ha' hz').resolve_left hq
          have hW := (primepow_dvd_difference_or_sum hc.ne' hpr ha' hw').resolve_left hwq
          have hd := dvd_sub hZ hW
          have hEq : ((z:ℤ)+a)-((w:ℤ)+a)=(z:ℤ)-w := by ring
          rwa [hEq] at hd
      have hmo : w ≡ z [MOD c] := Nat.modEq_iff_dvd.mpr hd
      change w%c=z%c at hmo
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hw).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)] at hmo
      exact hmo.symm

  · change S.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

#print axioms crt_minus_one_bound
end OSP.Chaos
