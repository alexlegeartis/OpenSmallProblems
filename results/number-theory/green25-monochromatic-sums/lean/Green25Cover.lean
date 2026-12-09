import Green25Counting

open scoped BigOperators
namespace OSP.Green25

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem card_sub_preimage (U : Finset G) (u : G) :
    (Finset.univ.filter fun z => u-z ∈ U).card = U.card := by
  have hset : (Finset.univ.filter fun z => u-z ∈ U) = U.image (fun g => u-g) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨u-z,hz,by abel⟩
    · rintro ⟨g,hg,rfl⟩
      simpa only [sub_sub_cancel] using hg
  rw [hset, Finset.card_image_of_injective]
  intro x y h
  have h' := congrArg (fun z => u-z) h
  simpa only [sub_sub_cancel] using h'

theorem sum_sub_capture (U Good : Finset G) :
    (∑ z : G, (U.filter fun u => u-z ∈ Good).card) = U.card * Good.card := by
  classical
  calc
    _ = ∑ z : G, ∑ u ∈ U, if u-z ∈ Good then 1 else 0 := by
      simp only [Finset.sum_filter, Finset.card_eq_sum_ones]
    _ = ∑ u ∈ U, ∑ z : G, if u-z ∈ Good then 1 else 0 := Finset.sum_comm
    _ = ∑ _u ∈ U, Good.card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← card_sub_preimage Good u]
      simp only [Finset.sum_filter, Finset.card_eq_sum_ones]
    _ = _ := by simp

theorem some_sub_capture_halves (U Good : Finset G)
    (h : Fintype.card G ≤ 2*Good.card) :
    ∃ z : G, 2*(U.filter fun u => u-z ∉ Good).card ≤ U.card := by
  have hsum := sum_sub_capture U Good
  have hf : ∃ z : G, U.card ≤ 2*(U.filter fun u => u-z ∈ Good).card := by
    by_contra hno
    have hlt (z : G) : 2*(U.filter fun u => u-z ∈ Good).card < U.card := by
      exact Nat.lt_of_not_ge (fun hh => hno ⟨z,hh⟩)
    have hstrict :
        (∑ z : G, 2*(U.filter fun u => u-z ∈ Good).card) < ∑ _z : G, U.card :=
      Finset.sum_lt_sum (fun z hz => (hlt z).le) ⟨0,Finset.mem_univ _,hlt 0⟩
    rw [← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hstrict
    have h' := Nat.mul_le_mul_left U.card h
    apply (not_lt_of_ge _ ) hstrict
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h'
  obtain ⟨z,hz⟩ := hf
  have hdis : Disjoint (U.filter fun u => u-z ∈ Good) (U.filter fun u => u-z ∉ Good) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    exact (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hu).2
  have huni : (U.filter fun u => u-z ∈ Good) ∪ (U.filter fun u => u-z ∉ Good) = U := by
    ext u
    by_cases hh : u-z ∈ Good <;> simp [hh]
  have hp := Finset.card_union_of_disjoint hdis
  rw [huni] at hp
  exact ⟨z,by omega⟩

theorem greedy_translate_cover_bound (Good : Finset G) (hd : Fintype.card G ≤ 2*Good.card)
    (k : ℕ) (U : Finset G) :
    ∃ J : Finset G, J.card ≤ k ∧
      (U.filter fun u => ∀ z ∈ J, u-z ∉ Good).card * 2^k ≤ U.card := by
  classical
  induction k generalizing U with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := some_sub_capture_halves U Good hd
    let W := U.filter fun u => u-z ∉ Good
    obtain ⟨J,hJ,hbound⟩ := ih W
    refine ⟨insert z J, (Finset.card_insert_le z J).trans (Nat.succ_le_succ hJ), ?_⟩
    have h0 : (U.filter fun u => ∀ x ∈ insert z J, u-x ∉ Good) =
        W.filter (fun u => ∀ x ∈ J, u-x ∉ Good) := by
      ext u
      simp [W,and_assoc]
    rw [h0, pow_succ, ← Nat.mul_assoc]
    calc
      _ ≤ W.card*2 := Nat.mul_le_mul_right _ hbound
      _ ≤ U.card := by simpa [W, Nat.mul_comm] using hz

theorem translate_cover_of_half (Good : Finset G) (hd : Fintype.card G ≤ 2*Good.card)
    (k : ℕ) (hk : Fintype.card G < 2^k) :
    ∃ J : Finset G, J.card ≤ k ∧ ∀ u : G, ∃ z ∈ J, u-z ∈ Good := by
  classical
  obtain ⟨J,hJ,hb⟩ := greedy_translate_cover_bound Good hd k Finset.univ
  refine ⟨J,hJ,?_⟩
  intro u
  by_contra hno
  have hu : u ∈ (Finset.univ : Finset G).filter (fun q => ∀ z ∈ J, q-z ∉ Good) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz hgz => hno ⟨z,hz,hgz⟩⟩
  have hpos := Finset.card_pos.mpr ⟨u,hu⟩
  have hh := Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt hpos)
  simp only [Nat.one_mul,Finset.card_univ] at hh hb
  exact (not_lt_of_ge (hh.trans hb)) hk

#print axioms translate_cover_of_half
end OSP.Green25
