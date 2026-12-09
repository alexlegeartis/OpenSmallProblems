import Lean

namespace OSP.Green25

/-- Same high bits and same parity allow midpoint before or after reducing. -/
theorem midpoint_remainder {a b B : Nat}
    (hB : 0 < B) (hq : a / B = b / B) :
    ((a + b) / 2) % B = (a % B + b % B) / 2 := by
  have ha := Nat.mod_add_div a B
  have hb := Nat.mod_add_div b B
  rw [← hq] at hb
  have hsum : a + b = (a % B + b % B) + (B * (a / B)) * 2 := by omega
  have hsmall : (a % B + b % B) / 2 < B := by
    have ha' := Nat.mod_lt a hB
    have hb' := Nat.mod_lt b hB
    omega
  rw [hsum, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

/-- The least shared high quotient identifies the highest differing binary bit. -/
theorem exists_binary_split {ι : Type u} (a b : ι → Nat) (m : Nat)
    (ha : ∀ i, a i < 2 ^ m) (hb : ∀ i, b i < 2 ^ m)
    (hpar : ∀ i, a i % 2 = b i % 2)
    (hne : ∃ i, a i ≠ b i) :
    ∃ j, 2 ≤ j ∧ j ≤ m ∧ (∀ i, a i / 2 ^ j = b i / 2 ^ j) ∧
      ∃ i, (a i / 2 ^ (j-1)) % 2 ≠ (b i / 2 ^ (j-1)) % 2 := by
  classical
  let P := fun j : Nat => ∀ i, a i / 2 ^ j = b i / 2 ^ j
  have hm : P m := by
    intro i
    rw [Nat.div_eq_of_lt (ha i), Nat.div_eq_of_lt (hb i)]
  have hex (n : Nat) : P n → ∃ j, j ≤ n ∧ P j ∧ ∀ k < j, ¬P k := by
    induction n using Nat.strongRecOn with
    | ind n hi =>
      intro hn
      by_cases hh : ∃ k, k < n ∧ P k
      · obtain ⟨k,hk,hPk⟩ := hh
        obtain ⟨j,hjk,hPj,hmin⟩ := hi k hk hPk
        exact ⟨j, Nat.le_trans hjk (Nat.le_of_lt hk), hPj, hmin⟩
      · exact ⟨n, Nat.le_refl _, hn, fun k hk hPk => hh ⟨k,hk,hPk⟩⟩
  obtain ⟨j,hjm,hj,hmin⟩ := hex m hm
  have hnot0 : ¬ P 0 := by
    rintro h₀
    obtain ⟨i,hi⟩ := hne
    exact hi (by simpa using h₀ i)
  have hnot1 : ¬ P 1 := by
    intro h₁
    obtain ⟨i,hi⟩ := hne
    have hq : a i / 2 = b i / 2 := by simpa using h₁ i
    have h₁a := Nat.mod_add_div (a i) 2
    have h₁b := Nat.mod_add_div (b i) 2
    exact hi (by have := hpar i; omega)
  have hj2 : 2 ≤ j := by
    apply Classical.byContradiction
    intro hn
    have hcase : j = 0 ∨ j = 1 := by omega
    rcases hcase with h₀ | h₁
    · exact hnot0 (h₀ ▸ hj)
    · exact hnot1 (h₁ ▸ hj)
  have hn : ¬ P (j-1) := hmin _ (by omega)
  have hi : ∃ i, a i / 2 ^ (j-1) ≠ b i / 2 ^ (j-1) := by
    apply Classical.byContradiction
    intro hc
    apply hn
    intro i
    apply Classical.byContradiction
    intro hne'
    exact hc ⟨i,hne'⟩
  obtain ⟨i,hi⟩ := hi
  refine ⟨j, hj2, hjm, hj, i, ?_⟩
  intro hr
  have hq := hj i
  have hpow : 2 ^ (j-1) * 2 = (2:Nat)^j := by
    rw [← Nat.pow_succ]
    have ht : (j-1).succ = j := by omega
    rw [ht]
  have hq' : a i / 2 ^ (j-1) / 2 = b i / 2 ^ (j-1) / 2 := by
    simpa only [Nat.div_div_eq_div_mul, hpow] using hq
  have h₁a := Nat.mod_add_div (a i / 2 ^ (j-1)) 2
  have h₁b := Nat.mod_add_div (b i / 2 ^ (j-1)) 2
  exact hi (by omega)

theorem low_half_digit (a k : Nat) : (a / 2^k) % 2 = a % (2^k*2) / 2^k :=
  (Nat.mod_mul_right_div_self a (2^k) 2).symm

theorem quotient_bit_eq_iff_same_half (a b k : Nat) :
    (a / 2^k) % 2 = (b / 2^k) % 2 ↔
    (2^k ≤ a % (2^k*2) ↔ 2^k ≤ b % (2^k*2)) := by
  rw [low_half_digit a, low_half_digit b]
  have hp : 0 < (2:Nat)^k := Nat.two_pow_pos k
  have hA : a % (2^k*2) / 2^k < 2 :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt a (Nat.mul_pos hp (by decide)))
  have hB : b % (2^k*2) / 2^k < 2 :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt b (Nat.mul_pos hp (by decide)))
  rw [← Nat.one_le_div_iff hp, ← Nat.one_le_div_iff hp]
  generalize a % (2 ^ k * 2) / 2 ^ k = x at hA ⊢
  generalize b % (2 ^ k * 2) / 2 ^ k = y at hB ⊢
  omega

#print axioms midpoint_remainder
#print axioms exists_binary_split
#print axioms quotient_bit_eq_iff_same_half
end OSP.Green25

