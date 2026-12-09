import Green25Cover

open scoped BigOperators
namespace OSP.Green25

def encodeDigits {d : ℕ} (B : ℕ) (a : Fin d → ℕ) : ℕ :=
  ∑ i, a i * B ^ (i : ℕ)

theorem encodeDigits_succ {d : ℕ} (B : ℕ) (a : Fin (d+1) → ℕ) :
    encodeDigits B a = a 0 + B * encodeDigits B (fun i => a i.succ) := by
  unfold encodeDigits
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  ac_rfl

theorem encodeDigits_lt {d : ℕ} (B : ℕ) (_hB : 0 < B) (a : Fin d → ℕ)
    (ha : ∀ i, a i < B) : encodeDigits B a < B^d := by
  induction d with
  | zero => simp [encodeDigits]
  | succ d ih =>
    rw [encodeDigits_succ]
    have ht := ih (fun i => a i.succ) (fun i => ha i.succ)
    have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hm
    have hk := ha 0
    rw [pow_succ, Nat.mul_comm (B^d) B]
    omega

theorem encodeDigits_inj {d : ℕ} (B : ℕ) (hB : 0 < B) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < B) (hb : ∀ i, b i < B)
    (he : encodeDigits B a = encodeDigits B b) : a = b := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [encodeDigits_succ,encodeDigits_succ] at he
    have h₀ := congrArg (fun x => x % B) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0),Nat.mod_eq_of_lt (hb 0)] at h₀
    rw [h₀] at he
    have ht := (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he))
    have hr := ih _ _ (fun i => ha i.succ) (fun i => hb i.succ) ht
    funext i
    refine Fin.cases h₀ (fun j => congrFun hr j) i

theorem encodeDigits_midpoint {d : ℕ} (B : ℕ) (a b : Fin d → ℕ)
    (hp : ∀ i, a i % 2 = b i % 2) :
    2 * encodeDigits B (fun i => (a i+b i)/2) = encodeDigits B a + encodeDigits B b := by
  simp only [encodeDigits, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := hp i
  have ht : 2*((a i+b i)/2) = a i+b i := by omega
  rw [← Nat.mul_assoc,ht,Nat.add_mul]

#print axioms encodeDigits_lt
#print axioms encodeDigits_inj
#print axioms encodeDigits_midpoint

theorem encodeDigits_surj (d B : ℕ) (hB : 0 < B) (x : ℕ) (hx : x < B^d) :
    ∃ a : Fin d → ℕ, (∀ i, a i < B) ∧ encodeDigits B a = x := by
  induction d generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa [Nat.lt_one_iff] using hx
    exact ⟨fun _ => 0, by simp, by simp [encodeDigits,hx0]⟩
  | succ d ih =>
    have hq : x / B < B^d := by
      apply Nat.div_lt_of_lt_mul
      simpa [pow_succ, Nat.mul_comm] using hx
    obtain ⟨a,ha,he⟩ := ih (x/B) hq
    refine ⟨Fin.cases (x%B) a, ?_, ?_⟩
    · intro i
      exact Fin.cases (Nat.mod_lt x hB) (fun j => ha j) i
    · rw [encodeDigits_succ]
      simp only [Fin.cases_zero,Fin.cases_succ]
      rw [he]
      exact Nat.mod_add_div x B

#print axioms encodeDigits_surj
end OSP.Green25
