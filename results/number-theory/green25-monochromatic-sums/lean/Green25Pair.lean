import Green25Mixed
open scoped BigOperators
namespace OSP.Green25

noncomputable def normAt (m d x k : ℕ) : ℝ :=
  ∑ i, |normalizedRemainder (digitsOf d (2^m) x i) k|

noncomputable def closeCount (m d x k : ℕ) (δ : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin d => |normalizedRemainder (digitsOf d (2^m) x i) k| < δ).card

noncomputable def binaryWord (m d x k : ℕ) : Fin d → Bool :=
  fun i => decide ((digitsOf d (2^m) x i / 2^k) % 2 = 1)

theorem bitDifferences_binaryWord (m d a b k : ℕ) :
    bitDifferences d (binaryWord m d a k) (binaryWord m d b k) =
      Finset.univ.filter fun i : Fin d =>
        (digitsOf d (2^m) a i / 2^k) % 2 ≠ (digitsOf d (2^m) b i / 2^k) % 2 := by
  ext i
  simp only [bitDifferences,Finset.mem_filter, Finset.mem_univ,true_and]
  change (decide ((digitsOf d (2^m) a i / 2^k) % 2 = 1) ≠
      decide ((digitsOf d (2^m) b i / 2^k) % 2 = 1)) ↔ _
  generalize hX : (digitsOf d (2^m) a i / 2^k) % 2 = x
  generalize hY : (digitsOf d (2^m) b i / 2^k) % 2 = y
  have hx : x < 2 := hX ▸ Nat.mod_lt _ (by decide)
  have hy : y < 2 := hY ▸ Nat.mod_lt _ (by decide)
  interval_cases x <;> interval_cases y <;> decide

theorem pair_forces_rare_residue (M m d x y a b z : ℕ) (δ μ u : ℝ)
    (ha : a < M) (hb : b < M) (hne : x ≠ y) (hxM : x < M) (hyM : y < M)
    (hx : x % M = (a+z)%M) (hy : y % M = (b+z)%M)
    (hq : a / (2^m)^d = b / (2^m)^d)
    (hp : ∀ i, digitsOf d (2^m) a i % 2 = digitsOf d (2^m) b i % 2)
    (hδ : 0 ≤ δ) (hu : 2*u ≤ 3*δ^2*(d : ℝ))
    (t : ℕ) (ht : 19*δ*(d : ℝ) ≤ t) (c : (Fin d → Bool) → ℕ)
    (hc : ∀ A B, A ≠ B → c A = c B → t < (bitDifferences d A B).card)
    (he : ∀ k, 1 ≤ k → k+1 ≤ m → c (binaryWord m d a k) = c (binaryWord m d b k))
    (hQ : ∀ k, 1 ≤ k → k+1 ≤ m → normAt m d a k ≤ μ+u ∧ normAt m d b k ≤ μ+u)
    (hClose : ∀ k, 1 ≤ k → k+1 ≤ m →
      (closeCount m d a k δ : ℝ) ≤ 8*δ*(d : ℝ) ∧
      (closeCount m d b k δ : ℝ) ≤ 8*δ*(d : ℝ)) :
    ∃ k r, 1 ≤ k ∧ k+1 ≤ m ∧ r < M ∧ normAt m d r k ≤ μ-u ∧
      (x+y) % M = (2*r+2*z) % M := by
  have hneab : a ≠ b := by
    intro hab
    rw [hab, ← hy, Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM] at hx
    exact hne hx
  have hbase := Nat.two_pow_pos m
  have hN : ∃ i, digitsOf d (2^m) a i ≠ digitsOf d (2^m) b i :=
    mixed_difference (2^m) a b hbase hneab hq
  have hFar (k) (hk : 1 ≤ k) (hkm : k+1 ≤ m)
      (hi : ∃ i, (digitsOf d (2^m) a i/2^k)%2 ≠ (digitsOf d (2^m) b i/2^k)%2) :
      19*δ*(d : ℝ) ≤
      ((Finset.univ.filter fun i : Fin d =>
        (digitsOf d (2^m) a i/2^k)%2 ≠ (digitsOf d (2^m) b i/2^k)%2).card : ℝ) := by
    have hword : binaryWord m d a k ≠ binaryWord m d b k := by
      intro h
      obtain ⟨i,hi'⟩ := hi
      have hm : i ∈ bitDifferences d (binaryWord m d a k) (binaryWord m d b k) := by
        rw [bitDifferences_binaryWord]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
      simp [h,bitDifferences] at hm
    have hsep := hc _ _ hword (he k hk hkm)
    rw [bitDifferences_binaryWord] at hsep
    exact ht.trans (by exact_mod_cast hsep.le)
  obtain ⟨k,hk,hkm,hr⟩ := rare_midpoint_from_word_distance
    (digitsOf d (2^m) a) (digitsOf d (2^m) b) m
    (digitsOf_lt d (2^m) a hbase) (digitsOf_lt d (2^m) b hbase)
    hp hN δ μ u hδ (by simpa using hu) hQ (by simpa [closeCount] using hClose)
    (by simpa using hFar)
  let mid (i : Fin d) := (digitsOf d (2^m) a i + digitsOf d (2^m) b i)/2
  let r := encodeDigits (2^m) mid + (2^m)^d * (a/(2^m)^d)
  have hmid : 2*r = a+b := mixed_midpoint (2^m) a b hbase hq hp
  have hmr (i : Fin d) : mid i < 2^m := by
    have h₁ := digitsOf_lt d (2^m) a hbase i
    have h₂ := digitsOf_lt d (2^m) b hbase i
    dsimp [mid]
    omega
  have hdecode : digitsOf d (2^m) r = mid := digitsOf_encode_mixed _ _ hbase mid hmr
  refine ⟨k,r,hk,hkm,by omega,?_, same_shift_add_mod hx hy hmid⟩
  simpa [normAt,hdecode,mid] using hr

#print axioms pair_forces_rare_residue
end OSP.Green25
