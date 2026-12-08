import CyclicGraphCounts

open scoped BigOperators
namespace OSP.HarmonicTuran

attribute [local instance] Classical.propDecidable

abbrev CycleLength (n : ℕ) := { l // l ∈ Finset.Icc 2 (n/2) }
abbrev CycleInterval (n : ℕ) := Option (CycleLength n × Fin n)

noncomputable def cycleCoefficient {n : ℕ} : CycleInterval n → ℝ
  | none => harmonic (n/2)
  | some (L,_) => cyclicCoeff harmonic (n/2) L.val

def cycleContains {n : ℕ} (p : CycleInterval n) (e : Fin n × Fin n) : Prop :=
  e.1 < e.2 ∧ match p with
    | none => True
    | some (L,s) => circularOffset n s.val e.1.val < L.val ∧
                   circularOffset n s.val e.2.val < L.val

theorem cycleCoefficient_pos {n : ℕ} (hn : 2 ≤ n) (p : CycleInterval n) :
    0 < cycleCoefficient p := by
  cases p with
  | none =>
    have h : 0 < n/2 := by omega
    change 0 < 1 / ((n/2 : ℕ) : ℝ)
    positivity
  | some p =>
    exact cyclicCoeff_pos (Finset.mem_Icc.mp p.1.prop).1

theorem cycleDist_bounds {n : ℕ} (e : Fin n × Fin n) (h : e.1 < e.2) :
    0 < cyclicDistance e.1 e.2 ∧ cyclicDistance e.1 e.2 ≤ n/2 := by
  have hh : e.1.val < e.2.val := h
  have hj := e.2.isLt
  unfold cyclicDistance
  omega

theorem cycle_start_sum {n : ℕ} (e : Fin n × Fin n) (he : e.1 < e.2) (L : CycleLength n) :
    (∑ s : Fin n, if cycleContains (some (L,s)) e then cycleCoefficient (some (L,s)) else 0) =
      cyclicCoeff harmonic (n/2) L.val * ((L.val-cyclicDistance e.1 e.2 : ℕ) : ℝ) := by
  classical
  let c := cyclicCoeff harmonic (n/2) L.val
  let pr : Fin n → Prop := fun s => circularOffset n s.val e.1.val < L.val ∧
    circularOffset n s.val e.2.val < L.val
  have heq : (∑ s : Fin n, if cycleContains (some (L,s)) e then cycleCoefficient (some (L,s)) else 0) =
      ∑ s : Fin n, if pr s then c else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : pr s
    · have h' : cycleContains (some (L,s)) e := ⟨he,h⟩
      rw [if_pos h, if_pos h']
      rfl
    · have h' : ¬ cycleContains (some (L,s)) e := fun hc => h hc.2
      rw [if_neg h, if_neg h']
  rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  change c * ((starts e.1 e.2 L.val).card : ℝ) = _
  rw [starts_card e.1 e.2 he (Finset.mem_Icc.mp L.prop).2]

theorem cycle_weight_eq {n : ℕ} (e : Fin n × Fin n) :
    (∑ p : CycleInterval n, if cycleContains p e then cycleCoefficient p else 0) =
      if e.1 < e.2 then harmonic (cyclicDistance e.1 e.2) else 0 := by
  classical
  by_cases he : e.1 < e.2
  · rw [if_pos he, Fintype.sum_option, Fintype.sum_prod_type]
    have hn : cycleContains (none : CycleInterval n) e := ⟨he,trivial⟩
    rw [if_pos hn]
    have hs : (∑ L : CycleLength n, ∑ s : Fin n,
        if cycleContains (some (L,s)) e then cycleCoefficient (some (L,s)) else 0) =
        ∑ L : CycleLength n, cyclicCoeff harmonic (n/2) L.val *
          ((L.val-cyclicDistance e.1 e.2 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun L _ => cycle_start_sum e he L
    rw [hs, ← Finset.sum_subtype (Finset.Icc 2 (n/2)) (fun _ => Iff.rfl)
      (fun L => cyclicCoeff harmonic (n/2) L * ((L-cyclicDistance e.1 e.2 : ℕ) : ℝ))]
    exact (finite_hinge_icc harmonic (cycleDist_bounds e he).1 (cycleDist_bounds e he).2).symm
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro p _
    exact if_neg (fun hp => he hp.1)

noncomputable def cycleEnergy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ e : Fin n × Fin n, if e.1 < e.2 ∧ ¬ G.Adj e.1 e.2 then
    harmonic (cyclicDistance e.1 e.2) else 0

theorem cycle_energy_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    cycleEnergy G =
    energy (fun e => ∑ p : CycleInterval n, if cycleContains p e then cycleCoefficient p else 0)
      (fun e => ¬ G.Adj e.1 e.2) := by
  classical
  unfold cycleEnergy energy
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [cycle_weight_eq]
  by_cases h : e.1 < e.2 <;> by_cases he : G.Adj e.1 e.2 <;> simp [h,he]

theorem interval_count_filter {E I : Type*} [Fintype E] [Fintype I] (contains : I → E → Prop)
    (missing : E → Prop) (i : I) :
    intervalCount contains missing i = ((Finset.univ.filter fun e => contains i e ∧ missing e).card : ℝ) := by
  classical
  unfold intervalCount
  let pred : E → Prop := fun x => contains i x ∧ missing x
  have he : (∑ e : E, if contains i e ∧ missing e then (1 : ℝ) else 0) =
      ∑ e : E, if pred e then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : pred e
    · have h' : contains i e ∧ missing e := h
      rw [if_pos h]
    · have h' : ¬ (contains i e ∧ missing e) := h
      rw [if_neg h]
  rw [he]
  exact Finset.sum_boole _ _

theorem cycle_count_total {n : ℕ} (G : SimpleGraph (Fin n)) :
    intervalCount cycleContains (fun e => ¬G.Adj e.1 e.2) (none : CycleInterval n) =
      ((increasingMissing G).card : ℝ) := by
  classical
  rw [interval_count_filter]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, increasingMissing_mem]
  change ((e.1 < e.2 ∧ True) ∧ ¬ G.Adj e.1 e.2) ↔ _
  tauto

theorem cycle_count_window {n : ℕ} (G : SimpleGraph (Fin n)) (L : CycleLength n) (s : Fin n) :
    intervalCount cycleContains (fun e => ¬G.Adj e.1 e.2) (some (L,s)) =
      ((cycleCropMissing G s L.val).card : ℝ) := by
  classical
  rw [interval_count_filter]
  congr 2
  ext e
  unfold cycleCropMissing
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, increasingMissing_mem]
  change ((e.1 < e.2 ∧ _) ∧ ¬ G.Adj e.1 e.2) ↔ _
  tauto

theorem cycle_count_bound {n r : ℕ} (hr : 0 < r) (hd : r ∣ n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r+1)) (p : CycleInterval n) :
    intervalCount cycleContains (fun e => ¬(SimpleGraph.turanGraph n r).Adj e.1 e.2) p ≤
      intervalCount cycleContains (fun e => ¬G.Adj e.1 e.2) p := by
  cases p with
  | none =>
    rw [cycle_count_total, cycle_count_total]
    exact_mod_cast missing_turan_bound hr G hG
  | some p =>
    rcases p with ⟨L,s⟩
    rw [cycle_count_window, cycle_count_window]
    have hL : L.val ≤ n := by have := (Finset.mem_Icc.mp L.prop).2; omega
    exact_mod_cast cycleCrop_bound hr hd hL G hG s

theorem actual_cycle_minimum {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (hd : r ∣ n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r+1)) :
    cycleEnergy (SimpleGraph.turanGraph n r) ≤ cycleEnergy G := by
  rw [cycle_energy_eq, cycle_energy_eq]
  exact minimizes _ _ _ _ (cycleCoefficient_pos hn) (cycle_count_bound hr hd G hG)

#print axioms actual_cycle_minimum
end OSP.HarmonicTuran
