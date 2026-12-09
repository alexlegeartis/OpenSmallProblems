import Green25Binary
import Green25Crossing

open scoped BigOperators
namespace OSP.Green25

theorem midpoint_remainder_real {a b k : ℕ}
    (hq : a / (2^k*2) = b / (2^k*2)) (hp : a%2=b%2) :
    (((a+b)/2 % (2^k*2) : ℕ) : ℝ) =
      ((a % (2^k*2) : ℕ) + (b % (2^k*2) : ℕ) : ℝ) / 2 := by
  let B : ℕ := 2^k*2
  have hB : 0 < B := Nat.mul_pos (Nat.two_pow_pos k) (by decide)
  have hd : 2 ∣ B := ⟨2^k, Nat.mul_comm _ _⟩
  have ham : a % B % 2 = a % 2 := Nat.mod_mod_of_dvd _ hd
  have hbm : b % B % 2 = b % 2 := Nat.mod_mod_of_dvd _ hd
  have he : (a % B + b % B) % 2 = 0 := by omega
  change (((a+b)/2 % B : ℕ) : ℝ) = ((a%B : ℕ) + (b%B : ℕ) : ℝ) / 2
  rw [midpoint_remainder hB hq]
  have hh : ((a%B + b%B)/2)*2 = a%B+b%B := by omega
  have hcast : (((a%B + b%B)/2 : ℕ) : ℝ)*2 = (↑(a%B) + ↑(b%B) : ℝ) := by
    exact_mod_cast hh
  linarith only [hcast]

noncomputable def centeredRemainder (a k : ℕ) : ℝ :=
  (a % (2^k*2) : ℕ) - ((2^k : ℕ) : ℝ) + 1/2

theorem centeredRemainder_opposite {a b k : ℕ}
    (hb : (a / 2^k) % 2 ≠ (b / 2^k) % 2) :
    (centeredRemainder a k ≤ 0 ∧ 0 ≤ centeredRemainder b k) ∨
    (centeredRemainder b k ≤ 0 ∧ 0 ≤ centeredRemainder a k) := by
  have hn := mt (quotient_bit_eq_iff_same_half a b k).mpr hb
  have below (v : ℕ) (hv : ¬ 2^k ≤ v % (2^k*2)) : centeredRemainder v k ≤ 0 := by
    have h : v % (2^k*2)+1 ≤ 2^k := by omega
    have hc : ((v % (2^k*2) : ℕ) : ℝ)+1 ≤ ((2^k : ℕ) : ℝ) := by exact_mod_cast h
    unfold centeredRemainder
    linarith only [hc]
  have above (v : ℕ) (hv : 2^k ≤ v % (2^k*2)) : 0 ≤ centeredRemainder v k := by
    have hc : ((2^k : ℕ) : ℝ) ≤ ((v % (2^k*2) : ℕ) : ℝ) := by exact_mod_cast hv
    unfold centeredRemainder
    linarith only [hc]
  by_cases ha : 2^k ≤ a % (2^k*2)
  · have hb' : ¬2^k ≤ b % (2^k*2) := fun h => hn ⟨fun _ => h, fun _ => ha⟩
    exact Or.inr ⟨below b hb', above a ha⟩
  · have hb' : 2^k ≤ b % (2^k*2) := by
      by_contra h
      exact hn ⟨fun hh => (ha hh).elim, fun hh => (h hh).elim⟩
    exact Or.inl ⟨below a ha, above b hb'⟩

theorem centeredRemainder_midpoint {a b k : ℕ}
    (hq : a / (2^k*2) = b / (2^k*2)) (hp : a%2=b%2) :
    centeredRemainder ((a+b)/2) k =
      (centeredRemainder a k + centeredRemainder b k)/2 := by
  unfold centeredRemainder
  rw [midpoint_remainder_real hq hp]
  ring

#print axioms centeredRemainder_midpoint
#print axioms centeredRemainder_opposite


noncomputable def normalizedRemainder (a k : ℕ) : ℝ :=
  centeredRemainder a k / (((2^k*2 : ℕ) : ℝ))

theorem normalizedRemainder_average {a b k : ℕ}
    (hq : a / (2^k*2) = b / (2^k*2)) (hp : a%2=b%2) :
    normalizedRemainder ((a+b)/2) k =
      (normalizedRemainder a k + normalizedRemainder b k)/2 := by
  unfold normalizedRemainder
  rw [centeredRemainder_midpoint hq hp]
  ring

theorem normalizedRemainder_opposite {a b k : ℕ}
    (h : (a / 2^k) % 2 ≠ (b / 2^k) % 2) :
    (normalizedRemainder a k ≤ 0 ∧ 0 ≤ normalizedRemainder b k) ∨
    (normalizedRemainder b k ≤ 0 ∧ 0 ≤ normalizedRemainder a k) := by
  have hp : 0 ≤ (((2^k*2 : ℕ) : ℝ)) := by positivity
  unfold normalizedRemainder
  rcases centeredRemainder_opposite h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨div_nonpos_of_nonpos_of_nonneg h₁ hp, div_nonneg h₂ hp⟩
  · exact Or.inr ⟨div_nonpos_of_nonpos_of_nonneg h₁ hp, div_nonneg h₂ hp⟩

/-- Equal graph-color words with one distinct bit column force a rare midpoint. -/
theorem rare_midpoint_from_word_distance {ι : Type*} [Fintype ι]
    (a b : ι → ℕ) (m : ℕ)
    (ha : ∀ i, a i < 2 ^ m) (hb : ∀ i, b i < 2 ^ m)
    (hpar : ∀ i, a i % 2 = b i % 2) (hne : ∃ i, a i ≠ b i)
    (δ μ u : ℝ) (hδ : 0 ≤ δ) (hu : 2*u ≤ 3*δ^2*(Fintype.card ι : ℝ))
    (hQ : ∀ k, 1 ≤ k → k+1 ≤ m →
      (∑ i, |normalizedRemainder (a i) k|) ≤ μ+u ∧
      (∑ i, |normalizedRemainder (b i) k|) ≤ μ+u)
    (hNear : ∀ k, 1 ≤ k → k+1 ≤ m →
      ((Finset.univ.filter fun i => |normalizedRemainder (a i) k| < δ).card : ℝ) ≤
        8*δ*(Fintype.card ι : ℝ) ∧
      ((Finset.univ.filter fun i => |normalizedRemainder (b i) k| < δ).card : ℝ) ≤
        8*δ*(Fintype.card ι : ℝ))
    (hFar : ∀ k, 1 ≤ k → k+1 ≤ m →
      (∃ i, (a i/2^k)%2 ≠ (b i/2^k)%2) →
      19*δ*(Fintype.card ι : ℝ) ≤
        ((Finset.univ.filter fun i => (a i / 2^k)%2 ≠ (b i / 2^k)%2).card : ℝ)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ m ∧ (∑ i, |normalizedRemainder ((a i+b i)/2) k|) ≤ μ-u := by
  classical
  obtain ⟨j,hj,hjm,hq,hi⟩ := exists_binary_split a b m ha hb hpar hne
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel] at hi
  have hq' (i : ι) : a i / (2^k*2) = b i / (2^k*2) := by
    simpa only [pow_succ] using hq i
  refine ⟨k,hk,hjm,?_⟩
  let I := (Finset.univ : Finset ι)
  let D := I.filter fun i => (a i/2^k)%2 ≠ (b i/2^k)%2
  let A := I.filter fun i => |normalizedRemainder (a i) k| < δ
  let B := I.filter fun i => |normalizedRemainder (b i) k| < δ
  have hDI : D ⊆ I := Finset.filter_subset _ _
  have hA (i) (hi : i ∉ A) : δ ≤ |normalizedRemainder (a i) k| := by
    apply le_of_not_gt
    intro ht
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
  have hB (i) (hi : i ∉ B) : δ ≤ |normalizedRemainder (b i) k| := by
    apply le_of_not_gt
    intro ht
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
  have hsgn (i) (hi : i ∈ D) := normalizedRemainder_opposite (Finset.mem_filter.mp hi).2
  have he := hNear k hk hjm
  have hf := hFar k hk hjm hi
  have hdrop := block_midpoint_drop_after_exceptions I D A B hDI
    (fun i => normalizedRemainder (a i) k) (fun i => normalizedRemainder (b i) k)
    hδ hf he.1 he.2 hA hB hsgn
  have hgoal := hQ k hk hjm
  simp only [normalizedRemainder_average (hq' _) (hpar _)]
  linarith only [hdrop,hgoal.1,hgoal.2,hu]

#print axioms rare_midpoint_from_word_distance
end OSP.Green25
