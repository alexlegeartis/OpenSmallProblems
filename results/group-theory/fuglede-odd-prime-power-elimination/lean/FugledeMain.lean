import FugledeCRT
import FugledeArithmetic
import FugledeTrivial

namespace OSP.Fuglede

abbrev CyclicRows (N m : ℕ) := Fin m → ZMod N
abbrev CyclicCols (N m : ℕ) := Fin m → Character (ZMod N)

def DualTiles {N m : ℕ} (B : CyclicCols N m) : Prop :=
  Tiles (Set.range (fun i => Additive.ofMul (B i)))

set_option linter.unusedVariables false in
inductive CRTProjectionTrace (m : ℕ) : (N M : ℕ) →
    CyclicRows N m → CyclicCols N m → CyclicRows M m → CyclicCols M m → Prop
  | refl {N} (A : CyclicRows N m) (B : CyclicCols N m) : CRTProjectionTrace m N N A B A B
  | step {N M K p a} (heq : N = M*p^a) (hc : M.Coprime p)
      (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hn : ¬p ∣ m)
      (A : CyclicRows N m) (B : CyclicCols N m)
      (C : CyclicRows K m) (D : CyclicCols K m)
      (tail : CRTProjectionTrace m M K
        (projectRows M p a m hc (heq ▸ A)) (projectColumns M p a m hc (heq ▸ B)) C D) :
      CRTProjectionTrace m N K A B C D
  | trans {N M K} {A : CyclicRows N m} {B : CyclicCols N m}
      {C : CyclicRows M m} {D : CyclicCols M m} {E : CyclicRows K m} {F : CyclicCols K m} :
      CRTProjectionTrace m N M A B C D → CRTProjectionTrace m M K C D E F →
      CRTProjectionTrace m N K A B E F

theorem cyclic_core_projection (N m : ℕ) (hN : 0 < N)
    (A : CyclicRows N m) (B : CyclicCols N m) (h : SpectralPair m A B) :
    ∃ M, 0 < M ∧ M ∣ N ∧ IsCore M m ∧
      (∀ p, p.Prime → (p ∣ M ↔ p ∣ N ∧ (p = 2 ∨ p ∣ m))) ∧
      (∀ p, (p = 2 ∨ p ∣ m) → M.factorization p = N.factorization p) ∧
      ∃ C : CyclicRows M m, ∃ D : CyclicCols M m,
        SpectralPair m C D ∧ CRTProjectionTrace m N M A B C D ∧
        (Tiles (Set.range A) ↔ Tiles (Set.range C)) ∧ (DualTiles B ↔ DualTiles D) := by
  let Q (M : ℕ) := ∃ C : CyclicRows M m, ∃ D : CyclicCols M m,
        SpectralPair m C D ∧ CRTProjectionTrace m N M A B C D ∧
        (Tiles (Set.range A) ↔ Tiles (Set.range C)) ∧ (DualTiles B ↔ DualTiles D)
  have hQN : Q N := ⟨A,B,h,.refl A B,Iff.rfl,Iff.rfl⟩
  have hstep : ∀ M p a : ℕ, 0 < M → 0 < a → p.Prime → Odd p → M.Coprime p →
      ¬ p ∣ m → Q (M * p ^ a) → Q M := by
    rintro M p a hM ha hp ho hc hm ⟨C,D,hCD,htr,htA,htB⟩
    have hgt : 2 < p := by
      have hlo := hp.two_le
      have hne : p ≠ 2 := fun he => (by decide : ¬ Odd (2 : ℕ)) (he ▸ ho)
      omega
    obtain ⟨hs,ht1,ht2⟩ := cyclic_single_elimination M p a m hM hp hgt hc hm C D hCD
    let E := projectRows M p a m hc C
    let F := projectColumns M p a m hc D
    refine ⟨E,F,hs,.trans htr ?_,htA.trans ht1,htB.trans ht2⟩
    exact .step rfl hc hp ho ha hm C D E F (.refl E F)
  obtain ⟨M,hM,hMN,hQ,hcore,hsupport,hpowers⟩ := exists_exact_cyclic_core Q m hstep N hN hQN
  exact ⟨M,hM,hMN,hcore,hsupport,hpowers,hQ⟩

def CyclicSpectralToTiling : Prop :=
  ∀ N m, 0 < N → ∀ (A : CyclicRows N m) (B : CyclicCols N m),
    SpectralPair m A B → Tiles (Set.range A)

def CyclicCoreSpectralToTiling : Prop :=
  ∀ N m, 0 < N → IsCore N m → ∀ (A : CyclicRows N m) (B : CyclicCols N m),
    SpectralPair m A B → Tiles (Set.range A)

theorem cyclic_fuglede_iff_core : CyclicSpectralToTiling ↔ CyclicCoreSpectralToTiling := by
  constructor
  · intro h N m hN _ A B hs
    exact h N m hN A B hs
  · intro h N m hN A B hs
    obtain ⟨M,hM,_,hCore,_,_,C,D,hs',_,ht,_⟩ := cyclic_core_projection N m hN A B hs
    exact ht.mpr (h M m hM hCore C D hs')

def LabaPrimePower : Prop :=
  ∀ p a m, p.Prime → 0 < a → ∀ (A : CyclicRows (p^a) m) (B : CyclicCols (p^a) m),
    SpectralPair m A B → Tiles (Set.range A)

def SongWangTwoPrimes : Prop :=
  ∀ p q a b m, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ (A : CyclicRows (p^a*q^b) m) (B : CyclicCols (p^a*q^b) m),
      SpectralPair m A B → Tiles (Set.range A)

theorem cyclic_spectral_small_prime_support (hLaba : LabaPrimePower) (hSW : SongWangTwoPrimes)
    (N m : ℕ) (hN : 0 < N) (A : CyclicRows N m) (B : CyclicCols N m) (h : SpectralPair m A B)
    (hm : m.primeFactors.card ≤ 1 ∨
      (m.primeFactors.card ≤ 2 ∧ (Odd N ∨ Even m))) : Tiles (Set.range A) := by
  obtain ⟨M,hM,hMN,hcore,_,_,C,D,hs,_,ht,_⟩ := cyclic_core_projection N m hN A B h
  apply ht.mpr
  have hb : M.primeFactors.card ≤ 2 := by
    rcases hm with h1 | ⟨h2,hNodd | hmEven⟩
    · have hh := cyclic_core_card_bound h.pos.ne' hcore
      omega
    · apply le_trans (cyclic_core_card_bound' h.pos.ne' hcore (Or.inl ?_)) h2
      intro hd
      obtain ⟨u,hu⟩ := hNodd
      obtain ⟨v,hv⟩ := hd.trans hMN
      omega
    · exact (cyclic_core_card_bound' h.pos.ne' hcore (Or.inr (even_iff_two_dvd.mp hmEven))).trans h2
  rcases factorization_at_most_two hM hb with h1 | h1 | h2
  · subst M
    have hpos : Nonempty (Fin m) := ⟨⟨0,h.pos⟩⟩
    apply tiles_zmod_one
    exact ⟨C (Classical.choice hpos), ⟨_,rfl⟩⟩
  · obtain ⟨p,a,hp,ha,rfl⟩ := h1
    exact hLaba p a m hp ha C D hs
  · obtain ⟨p,q,a,b,hp,hq,hpq,ha,hbpos,rfl⟩ := h2
    exact hSW p q a b m hp hq hpq ha hbpos C D hs

theorem cyclic_spectral_prime_power_cardinality (hLaba : LabaPrimePower) (hSW : SongWangTwoPrimes)
    (N m p a : ℕ) (hN : 0 < N) (hp : p.Prime) (hm : m = p^a)
    (A : CyclicRows N m) (B : CyclicCols N m) (h : SpectralPair m A B) :
    Tiles (Set.range A) := by
  apply cyclic_spectral_small_prime_support hLaba hSW N m hN A B h
  left
  subst m
  cases a with
  | zero => simp
  | succ a => simp [Nat.primeFactors_prime_pow (by omega : a+1 ≠ 0) hp]

#print axioms cyclic_core_projection
#print axioms cyclic_fuglede_iff_core
#print axioms cyclic_spectral_small_prime_support
#print axioms cyclic_spectral_prime_power_cardinality
end OSP.Fuglede

