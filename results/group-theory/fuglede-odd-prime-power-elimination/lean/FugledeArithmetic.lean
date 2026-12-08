import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

namespace OSP.Fuglede

/-- No removable odd ambient prime remains. -/
def IsCore (N m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ∣ N → p ∣ m

theorem exists_exact_cyclic_core (Q : ℕ → Prop) (m : ℕ)
    (step : ∀ M p a : ℕ, 0 < M → 0 < a → p.Prime → Odd p → M.Coprime p →
      ¬ p ∣ m → Q (M * p ^ a) → Q M) (N : ℕ) (hN : 0 < N) (hQ : Q N) :
    ∃ M, 0 < M ∧ M ∣ N ∧ Q M ∧ IsCore M m ∧
      (∀ p, p.Prime → (p ∣ M ↔ p ∣ N ∧ (p = 2 ∨ p ∣ m))) ∧
      (∀ p, (p = 2 ∨ p ∣ m) → M.factorization p = N.factorization p) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hc : IsCore N m
    · refine ⟨N, hN, dvd_rfl, hQ, hc, ?_, fun _ _ => rfl⟩
      intro p hp
      refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
      rcases hp.eq_two_or_odd' with rfl | ho
      · exact Or.inl rfl
      · exact Or.inr (hc p hp ho h)
    · classical
      simp only [IsCore, not_forall] at hc
      obtain ⟨p, hp, hodd, hdiv, hnpm⟩ := hc
      let M := ordCompl[p] N
      let a := N.factorization p
      have hapos : 0 < a := (hp.dvd_iff_one_le_factorization hN.ne').mp hdiv
      have hM : 0 < M := Nat.ordCompl_pos p hN.ne'
      have hcop : M.Coprime p := (Nat.coprime_ordCompl hp hN.ne').symm
      have hfactor : M * p ^ a = N := by
        rw [Nat.mul_comm]
        exact Nat.ordProj_mul_ordCompl_eq_self N p
      have hMlt : M < N := by
        rw [← hfactor]
        simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp.one_lt hapos.ne') hM
      have hQ' : Q M := step M p a hM hapos hp hodd hcop hnpm (hfactor ▸ hQ)
      obtain ⟨K, hK, hKM, hKQ, hKC, hsupport, hexp⟩ := ih M hMlt hM hQ'
      have hMN : M ∣ N := Nat.ordCompl_dvd N p
      have hqp_of_keep (q : ℕ) (hg : q = 2 ∨ q ∣ m) : q ≠ p := by
        intro he
        rcases hg with h2 | hqm
        · subst q
          subst p
          exact (show ¬ Odd (2 : ℕ) by decide) hodd
        · exact hnpm (he ▸ hqm)
      refine ⟨K, hK, hKM.trans hMN, hKQ, hKC, ?_, ?_⟩
      · intro q hq
        rw [hsupport q hq]
        constructor
        · exact fun h => ⟨h.1.trans hMN, h.2⟩
        · rintro ⟨hd, hg⟩
          have hnqp : ¬ p ∣ q := fun h =>
            hqp_of_keep q hg ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
          exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd hd hnqp, hg⟩
      · intro q hg
        rw [hexp q hg]
        change (ordCompl[p] N).factorization q = N.factorization q
        rw [Nat.factorization_ordCompl, Finsupp.erase_ne (hqp_of_keep q hg)]

theorem cyclic_core_primeFactors_subset {M m : ℕ} (hm : m ≠ 0)
    (h : IsCore M m) : M.primeFactors ⊆ insert 2 m.primeFactors := by
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hqp.eq_two_or_odd' with rfl | hodd
  · simp
  · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hqp, h q hqp hodd hqd, hm⟩)

theorem cyclic_core_primeFactors_subset' {M m : ℕ} (hm : m ≠ 0)
    (h : IsCore M m) (h2 : ¬ 2 ∣ M ∨ 2 ∣ m) :
    M.primeFactors ⊆ m.primeFactors := by
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  refine Nat.mem_primeFactors.mpr ⟨hqp, ?_, hm⟩
  rcases hqp.eq_two_or_odd' with rfl | hodd
  · exact h2.resolve_left (fun hn => hn hqd)
  · exact h q hqp hodd hqd

theorem cyclic_core_card_bound {M m : ℕ} (hm : m ≠ 0) (h : IsCore M m) :
    M.primeFactors.card ≤ m.primeFactors.card + 1 :=
  (Finset.card_le_card (cyclic_core_primeFactors_subset hm h)).trans (Finset.card_insert_le _ _)

theorem cyclic_core_card_bound' {M m : ℕ} (hm : m ≠ 0)
    (h : IsCore M m) (h2 : ¬ 2 ∣ M ∨ 2 ∣ m) :
    M.primeFactors.card ≤ m.primeFactors.card :=
  Finset.card_le_card (cyclic_core_primeFactors_subset' hm h h2)

#print axioms OSP.Fuglede.exists_exact_cyclic_core
#print axioms OSP.Fuglede.cyclic_core_card_bound
#print axioms OSP.Fuglede.cyclic_core_card_bound'

/-- Split the cases in the two-prime theorem and avoid treating powers as two-prime. -/
theorem factorization_at_most_two {N : ℕ} (hN : 0 < N)
    (h : N.primeFactors.card ≤ 2) :
    N = 1 ∨
    (∃ p a : ℕ, p.Prime ∧ 0 < a ∧ N = p ^ a) ∨
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧
      N = p ^ a * q ^ b) := by
  classical
  have hprod : ∏ i ∈ N.primeFactors, i ^ N.factorization i = N := by
    exact Nat.prod_factorization_pow_eq_self hN.ne'
  have hcases : N.primeFactors.card = 0 ∨ N.primeFactors.card = 1 ∨
      N.primeFactors.card = 2 := by omega
  rcases hcases with hz | hone | htwo
  · exact Or.inl ((Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hz)).resolve_left hN.ne')
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (show p ∈ N.primeFactors by rw [hp]; simp)
    refine Or.inr (Or.inl ⟨p, N.factorization p, hpp,
      (hpp.dvd_iff_one_le_factorization hN.ne').mp hpd, ?_⟩)
    simpa [hp] using hprod.symm
  · obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp htwo
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (show p ∈ N.primeFactors by rw [heq]; simp)
    obtain ⟨hqq, hqd, _⟩ := Nat.mem_primeFactors.mp (show q ∈ N.primeFactors by rw [heq]; simp)
    refine Or.inr (Or.inr ⟨p, q, N.factorization p, N.factorization q, hpp, hqq, hpq,
      (hpp.dvd_iff_one_le_factorization hN.ne').mp hpd,
      (hqq.dvd_iff_one_le_factorization hN.ne').mp hqd, ?_⟩)
    simpa [heq, Finset.prod_insert, hpq] using hprod.symm

#print axioms OSP.Fuglede.factorization_at_most_two
end OSP.Fuglede
