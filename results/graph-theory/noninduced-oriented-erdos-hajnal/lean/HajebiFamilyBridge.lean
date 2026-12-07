import HajebiAcyclic
set_option autoImplicit false
universe u
namespace OSP.HajebiCore

private theorem uniform_nat_bound (k : Nat) (len : Fin k → Nat) :
    ∃ r : Nat, 3 ≤ r ∧ ∀ i, len i < r := by
  induction k with
  | zero => exact ⟨3, Nat.le_refl _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨r, hr, hsmall⟩ := ih (fun i => len i.castSucc)
    refine ⟨r + len (Fin.last k) + 1, by omega, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · omega
    · intro j
      have ht := hsmall j
      omega

private theorem no_family_copy {k n r : Nat} {V : Fin k → Type}
    {H : (i : Fin k) → Digraph (V i)} (len : Fin k → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (hbound : ∀ i, len i < r) {D : Digraph (Fin n)}
    (hshort : ∀ j, 0 < j → j < r → ¬ ClosedWalk D j) :
    ∀ i, ¬ SubdigraphCopy (H i) D := by
  intro i
  have h := hl i
  exact no_copy_of_short_walk (by omega) (hbound i) (cycle i) hshort

theorem cyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : AmplificationInput)
    (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  obtain ⟨M, hM⟩ := amplify r c hr hc
  let m := M + N + 2
  have hm : 0 < m := by omega
  have hMm : M ≤ m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm (hM m hMm hm)
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_, ?_⟩
  · intro k s hs ha
    exact Nat.pow_lt_pow_left (hsmall k s hs ha) (by omega)
  · intro q col hcol
    have hcap := color_capacity hsmall col hcol
    have hcadd : (c - 1) + 1 = c := by omega
    have hprod : m^(c-1) * m = m^c := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, hcadd]
    have hq : m^(c-1) < q := by
      apply Nat.lt_of_not_ge
      intro hle
      have hmul := Nat.mul_le_mul_right (m-1) hle
      have hpos : 0 < m^(c-1) := Nat.pow_pos hm
      have hlt : m^(c-1) * (m-1) < m^(c-1) * m :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      rw [hprod] at hlt
      exact Nat.not_lt_of_ge hcap (Nat.lt_of_le_of_lt hmul hlt)
    have h := Nat.pow_lt_pow_left hq (show c ≠ 0 by omega)
    rw [← Nat.pow_mul, Nat.mul_comm (c-1) c, Nat.pow_mul] at h
    exact h

theorem cyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : AmplificationInput)
    (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  let c := d + 2
  have hc : 0 < c := by omega
  obtain ⟨M, hM⟩ := amplify r c hr hc
  let m := M + N + B + 2
  have hm : 0 < m := by omega
  have hMm : M ≤ m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm (hM m hMm hm)
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_⟩
  intro a q s hs hi col hcol
  have ha := hsmall a s hs (independent_is_acyclic hi)
  have hcap := color_capacity hsmall col hcol
  have hq : m^(d+1) < q := by
    apply Nat.lt_of_not_ge
    intro hle
    have hmul := Nat.mul_le_mul_right (m-1) hle
    have hpos : 0 < m^(d+1) := Nat.pow_pos hm
    have hlt : m^(d+1) * (m-1) < m^(d+1) * m :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hp : m^(d+1) * m = m^c := (Nat.pow_succ m (d+1)).symm
    rw [hp] at hlt
    exact Nat.not_lt_of_ge hcap (Nat.lt_of_le_of_lt hmul hlt)
  have ham : max 1 a ≤ m := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hpow := Nat.pow_le_pow_left ham d
  have hBm : B < m := by omega
  have hdpos : 0 < m^d := Nat.pow_pos hm
  calc
    B * (max 1 a)^d ≤ B * m^d := Nat.mul_le_mul_left B hpow
    _ < m * m^d := Nat.mul_lt_mul_of_pos_right hBm hdpos
    _ = m^(d+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < q := hq

end OSP.HajebiCore
#print axioms OSP.HajebiCore.cyclic_family_counterexamples
#print axioms OSP.HajebiCore.cyclic_family_no_polynomial

namespace OSP.HajebiCore

/-- An oriented graph which is not acyclic has a closed walk of length at least three. -/
theorem closed_walk_of_not_acyclic {V : Type u} {H : Digraph V}
    (hor : Oriented H) (hcyc : ¬ AcyclicOn H (fun _ => True)) :
    ∃ l : Nat, 3 ≤ l ∧ ClosedWalk H l := by
  have hw : ∃ l : Nat, 0 < l ∧ CycleIn H (fun _ => True) l := by
    apply Classical.byContradiction
    intro h
    apply hcyc
    intro l hl cyc
    exact h ⟨l, hl, cyc⟩
  obtain ⟨l, hl, x, hx, harc, _, _⟩ := hw
  refine ⟨l, ?_, x, hx, harc⟩
  apply Nat.le_of_not_gt
  intro hlt
  have h0 := harc ⟨0, hl⟩
  change H (x 0) (x 1) at h0
  by_cases h1 : l = 1
  · rw [h1] at hx
    rw [hx] at h0
    exact hor.1 _ h0
  · have h2 : l = 2 := by omega
    have hback := harc ⟨1, by omega⟩
    change H (x 1) (x 2) at hback
    rw [h2] at hx
    rw [hx] at hback
    exact hor.2 _ _ h0 hback

/-- The negative direction for a finite family stated directly with the negation
of the same acyclicity predicate used in the positive direction. -/
theorem nonacyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : AmplificationInput) (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cyclic_family_counterexamples H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify c N hc

/-- The corresponding statement for every polynomial upper envelope. -/
theorem nonacyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : AmplificationInput) (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cyclic_family_no_polynomial H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify B d N

end OSP.HajebiCore
#print axioms OSP.HajebiCore.closed_walk_of_not_acyclic
#print axioms OSP.HajebiCore.nonacyclic_family_counterexamples
#print axioms OSP.HajebiCore.nonacyclic_family_no_polynomial

namespace OSP.HajebiCore

/-- Only cofinally many orders are needed, separately for each pair of parameters. -/
def CofinalAmplificationInput : Prop :=
  ∀ r c : Nat, 3 ≤ r → 0 < c → ∀ M : Nat,
    ∃ m : Nat, M < m ∧ ∃ A : Hyperdigraph (Fin (m^c)) r,
      LocalLex A ∧ (∀ a, A a → Function.Injective a) ∧ Rich A m

theorem eventual_to_cofinal (h : AmplificationInput) : CofinalAmplificationInput := by
  intro r c hr hc N
  obtain ⟨M, hM⟩ := h r c hr hc
  exact ⟨M + N + 1, by omega, hM _ (by omega) (by omega)⟩

theorem cofinal_cyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : CofinalAmplificationInput)
    (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  obtain ⟨m, hmBig, hA⟩ := amplify r c hr hc (N + 1)
  have hm : 0 < m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm hA
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_, ?_⟩
  · intro k s hs ha
    exact Nat.pow_lt_pow_left (hsmall k s hs ha) (by omega)
  · intro q col hcol
    have hcap := color_capacity hsmall col hcol
    have hcadd : (c - 1) + 1 = c := by omega
    have hprod : m^(c-1) * m = m^c := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, hcadd]
    have hq : m^(c-1) < q := by
      apply Nat.lt_of_not_ge
      intro hle
      have hmul := Nat.mul_le_mul_right (m-1) hle
      have hpos : 0 < m^(c-1) := Nat.pow_pos hm
      have hlt : m^(c-1) * (m-1) < m^(c-1) * m :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      rw [hprod] at hlt
      exact Nat.not_lt_of_ge hcap (Nat.lt_of_le_of_lt hmul hlt)
    have h := Nat.pow_lt_pow_left hq (show c ≠ 0 by omega)
    rw [← Nat.pow_mul, Nat.mul_comm (c-1) c, Nat.pow_mul] at h
    exact h

theorem cofinal_cyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : CofinalAmplificationInput)
    (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  let c := d + 2
  have hc : 0 < c := by omega
  obtain ⟨m, hmBig, hA⟩ := amplify r c hr hc (N + B + 1)
  have hm : 0 < m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm hA
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_⟩
  intro a q s hs hi col hcol
  have ha := hsmall a s hs (independent_is_acyclic hi)
  have hcap := color_capacity hsmall col hcol
  have hq : m^(d+1) < q := by
    apply Nat.lt_of_not_ge
    intro hle
    have hmul := Nat.mul_le_mul_right (m-1) hle
    have hpos : 0 < m^(d+1) := Nat.pow_pos hm
    have hlt : m^(d+1) * (m-1) < m^(d+1) * m :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hp : m^(d+1) * m = m^c := (Nat.pow_succ m (d+1)).symm
    rw [hp] at hlt
    exact Nat.not_lt_of_ge hcap (Nat.lt_of_le_of_lt hmul hlt)
  have ham : max 1 a ≤ m := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hpow := Nat.pow_le_pow_left ham d
  have hBm : B < m := by omega
  have hdpos : 0 < m^d := Nat.pow_pos hm
  calc
    B * (max 1 a)^d ≤ B * m^d := Nat.mul_le_mul_left B hpow
    _ < m * m^d := Nat.mul_lt_mul_of_pos_right hBm hdpos
    _ = m^(d+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < q := hq


theorem cofinal_nonacyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : CofinalAmplificationInput) (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cofinal_cyclic_family_counterexamples H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify c N hc

/-- The corresponding statement for every polynomial upper envelope. -/
theorem cofinal_nonacyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : CofinalAmplificationInput) (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cofinal_cyclic_family_no_polynomial H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify B d N


end OSP.HajebiCore
#print axioms OSP.HajebiCore.eventual_to_cofinal
#print axioms OSP.HajebiCore.cofinal_nonacyclic_family_counterexamples
#print axioms OSP.HajebiCore.cofinal_nonacyclic_family_no_polynomial
