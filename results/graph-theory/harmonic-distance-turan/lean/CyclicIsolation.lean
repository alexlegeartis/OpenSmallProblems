import CyclicGraph

open scoped BigOperators
namespace OSP.HarmonicTuran

def absGap (a b : ℕ) := max (a-b) (b-a)

theorem cyclicGap_offset {n : ℕ} (s i j : Fin n) (hij : i < j) :
    cyclicDistance i j = min
      (absGap (circularOffset n s.val i.val) (circularOffset n s.val j.val))
      (n - absGap (circularOffset n s.val i.val) (circularOffset n s.val j.val)) := by
  have hh : i.val < j.val := hij
  have hs := s.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hx := circularOffset_lt hs hi
  rw [circularOffset_pair hs hh hj]
  unfold cyclicDistance absGap
  split <;> omega

theorem window_isolates_pair {n : ℕ} (i j : Fin n) (hij : i < j) :
    ∃ s : Fin n, let d := cyclicDistance i j
      circularOffset n s.val i.val < d+1 ∧ circularOffset n s.val j.val < d+1 ∧
        ∀ x y : Fin n, x < y →
          circularOffset n s.val x.val < d+1 → circularOffset n s.val y.val < d+1 →
          (x,y) ≠ (i,j) → cyclicDistance x y < d := by
  have hh : i.val < j.val := hij
  have hC : ∃ s : Fin n,
      (circularOffset n s.val i.val = 0 ∧ circularOffset n s.val j.val = cyclicDistance i j) ∨
      (circularOffset n s.val j.val = 0 ∧ circularOffset n s.val i.val = cyclicDistance i j) := by
    by_cases h : j.val-i.val ≤ n-(j.val-i.val)
    · refine ⟨i,Or.inl ⟨?_,?_⟩⟩
      · simp [circularOffset]
      · simp [cyclicDistance, min_eq_left h, circularOffset, hh.le]
    · refine ⟨j,Or.inr ⟨?_,?_⟩⟩
      · simp [circularOffset]
      · simp [cyclicDistance, min_eq_right (Nat.le_of_not_ge h), circularOffset, not_le.mpr hh]
  obtain ⟨s,hs⟩ := hC
  refine ⟨s,?_,?_,?_⟩
  · rcases hs with ⟨hs,_⟩ | ⟨_,hs⟩ <;> omega
  · rcases hs with ⟨_,hs⟩ | ⟨hs,_⟩ <;> omega
  · intro x y hxy hX hY hne
    let d := cyclicDistance i j
    let X := circularOffset n s.val x.val
    let Y := circularOffset n s.val y.val
    change X < d+1 at hX
    change Y < d+1 at hY
    have hg : cyclicDistance x y ≤ absGap X Y := by
      exact (cyclicGap_offset s x y hxy).trans_le (min_le_left _ _)
    have inj {u v : Fin n} (h : circularOffset n s.val u.val = circularOffset n s.val v.val) :
        u = v := Fin.ext (by
      have h' := congrArg (shift n s.val) h
      rw [shift_offset s.isLt u.isLt, shift_offset s.isLt v.isLt] at h'
      exact h')
    by_contra ht
    have hXY : (X=0 ∧ Y=d) ∨ (Y=0 ∧ X=d) := by
      unfold absGap at hg
      change ¬ cyclicDistance x y < d at ht
      omega
    rcases hs with ⟨hi,hj⟩ | ⟨hj,hi⟩ <;> rcases hXY with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact hne (Prod.ext (inj (h0.trans hi.symm)) (inj (h1.trans hj.symm)))
    · have hxi : x = j := inj (h1.trans hj.symm)
      have hyj : y = i := inj (h0.trans hi.symm)
      subst x; subst y
      exact (lt_asymm hxy hij)
    · have hxi : x = j := inj (h0.trans hj.symm)
      have hyj : y = i := inj (h1.trans hi.symm)
      subst x; subst y
      exact (lt_asymm hxy hij)
    · exact hne (Prod.ext (inj (h1.trans hi.symm)) (inj (h0.trans hj.symm)))


theorem cycleTuran_missing {n r : ℕ} (hd : r ∣ n) (i j : Fin n) (hij : i < j) :
    ¬(SimpleGraph.turanGraph n r).Adj i j ↔ r ∣ cyclicDistance i j := by
  have hh : i.val < j.val := hij
  have hD : j.val-i.val ≤ n := by have := j.isLt; omega
  rw [SimpleGraph.turanGraph_adj, not_ne_iff]
  change i.val ≡ j.val [MOD r] ↔ _
  rw [Nat.modEq_iff_dvd' hh.le]
  unfold cyclicDistance
  by_cases h : j.val-i.val ≤ n-(j.val-i.val)
  · rw [min_eq_left h]
  · rw [min_eq_right (Nat.le_of_not_ge h)]
    constructor
    · exact Nat.dvd_sub hd
    · intro hv
      have hh' : n-(n-(j.val-i.val)) = j.val-i.val := by omega
      exact hh' ▸ Nat.dvd_sub hd hv

theorem cycle_unique_short {n : ℕ} (G T : SimpleGraph (Fin n))
    (hc : ∀ L s, intervalCount cycleContains (fun e => ¬T.Adj e.1 e.2) (some (L,s)) =
      intervalCount cycleContains (fun e => ¬G.Adj e.1 e.2) (some (L,s))) :
    ∀ i j : Fin n, i < j → cyclicDistance i j < n/2 → (G.Adj i j ↔ T.Adj i j) := by
  classical
  intro i j hij hdj
  generalize he : cyclicDistance i j = d
  induction d using Nat.strong_induction_on generalizing i j with
  | h d ih =>
    obtain ⟨s,hi,hj,hs⟩ := window_isolates_pair i j hij
    let L : CycleLength n := ⟨d+1, Finset.mem_Icc.mpr
      ⟨by have := (cycleDist_bounds (i,j) hij).1; change 0 < cyclicDistance i j at this; omega,
        by omega⟩⟩
    let ind (H : SimpleGraph (Fin n)) (e : Fin n × Fin n) : ℝ :=
      if cycleContains (some (L,s)) e ∧ ¬H.Adj e.1 e.2 then 1 else 0
    have bridge (H : SimpleGraph (Fin n)) :
        intervalCount cycleContains (fun e => ¬H.Adj e.1 e.2) (some (L,s)) =
        ∑ e : Fin n × Fin n, ind H e := by
      unfold intervalCount
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : cycleContains (some (L,s)) e ∧ ¬H.Adj e.1 e.2 <;> simp [ind,h]
    have hc' := hc L s
    rw [bridge T, bridge G, ← Finset.sum_erase_add _ _ (Finset.mem_univ (i,j)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (i,j))] at hc'
    have hsum : (∑ e ∈ Finset.univ.erase (i,j), ind T e) =
        ∑ e ∈ Finset.univ.erase (i,j), ind G e := by
      apply Finset.sum_congr rfl
      rintro ⟨x,y⟩ hp
      by_cases h : cycleContains (some (L,s)) (x,y)
      · have ⟨hlt,hx,hy⟩ := h
        have hx' : circularOffset n s.val x.val < cyclicDistance i j+1 := by
          change circularOffset n s.val x.val < d+1 at hx
          rwa [he]
        have hy' : circularOffset n s.val y.val < cyclicDistance i j+1 := by
          change circularOffset n s.val y.val < d+1 at hy
          rwa [he]
        have hh := hs x y hlt hx' hy' (Finset.ne_of_mem_erase hp)
        rw [he] at hh
        have heq := ih (cyclicDistance x y) hh x y hlt (by omega) rfl
        simp [ind,h,heq]
      · simp [ind,h]
    rw [hsum] at hc'
    have hh' : ind T (i,j) = ind G (i,j) := add_left_cancel hc'
    have hh : cycleContains (some (L,s)) (i,j) :=
      ⟨hij, by change circularOffset n s.val i.val < d+1; simpa [he] using hi,
        by change circularOffset n s.val j.val < d+1; simpa [he] using hj⟩
    by_cases hT : T.Adj i j <;> by_cases hG : G.Adj i j <;> simp [ind,hh,hT,hG] at hh' ⊢


theorem actual_cycle_unique {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (hd : r ∣ n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r+1))
    (he : cycleEnergy G = cycleEnergy (SimpleGraph.turanGraph n r)) :
    G = SimpleGraph.turanGraph n r := by
  classical
  let T := SimpleGraph.turanGraph n r
  change cycleEnergy G = cycleEnergy T at he
  rw [cycle_energy_eq,cycle_energy_eq] at he
  have hc := equal_counts cycleContains cycleCoefficient
    (fun e => ¬T.Adj e.1 e.2) (fun e => ¬G.Adj e.1 e.2)
    (cycleCoefficient_pos hn) (cycle_count_bound hr hd G hG) he.symm
  have ht := hc none
  rw [cycle_count_total,cycle_count_total] at ht
  have ht' : (increasingMissing T).card = (increasingMissing G).card := by exact_mod_cast ht
  have short := cycle_unique_short G T (fun L s => hc (some (L,s)))
  have hs : increasingMissing T = increasingMissing G := by
    by_cases h : r ∣ n/2
    · symm
      apply Finset.eq_of_subset_of_card_le _ ht'.le
      intro p hp
      obtain ⟨hl, hm⟩ := (increasingMissing_mem G p).mp hp
      refine (increasingMissing_mem T p).mpr ⟨hl,?_⟩
      by_cases hshort : cyclicDistance p.1 p.2 < n/2
      · exact fun H => hm ((short _ _ hl hshort).mpr H)
      · have hb := (cycleDist_bounds p hl).2
        apply (cycleTuran_missing hd _ _ hl).mpr
        rwa [show cyclicDistance p.1 p.2 = n/2 by omega]
    · apply Finset.eq_of_subset_of_card_le _ ht'.ge
      intro p hp
      obtain ⟨hl, hm⟩ := (increasingMissing_mem T p).mp hp
      refine (increasingMissing_mem G p).mpr ⟨hl,?_⟩
      by_cases hshort : cyclicDistance p.1 p.2 < n/2
      · exact fun H => hm ((short _ _ hl hshort).mp H)
      · have hb := (cycleDist_bounds p hl).2
        have hh := (cycleTuran_missing hd _ _ hl).mp hm
        rw [show cyclicDistance p.1 p.2 = n/2 by omega] at hh
        exact (h hh).elim
  have ordered (i j : Fin n) (hij : i < j) : G.Adj i j ↔ T.Adj i j := by
    have hh := congrArg (fun S : Finset (Fin n × Fin n) => (i,j) ∈ S) hs
    have hh' : (i,j) ∈ increasingMissing T ↔ (i,j) ∈ increasingMissing G := Iff.of_eq hh
    simp only [increasingMissing_mem, hij, true_and] at hh'
    simpa only [not_not] using (not_congr hh').symm
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ordered i j hij
  · subst j; simp
  · exact ⟨fun h => ((ordered j i hij).mp h.symm).symm,
      fun h => ((ordered j i hij).mpr h.symm).symm⟩

#print axioms actual_cycle_unique
end OSP.HarmonicTuran
