import LinearGraph

open scoped BigOperators
namespace OSP.HarmonicTuran

theorem linear_as_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    linearEnergy G = ∑ p ∈ increasingMissing G, harmonic (p.2.val-p.1.val) := by
  classical
  unfold linearEnergy increasingMissing
  symm
  rw [Finset.sum_filter]

def linearIndices (n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 ((n-1)/r)).biUnion fun k =>
    (Finset.range (n-k*r)).map ⟨fun i : ℕ => (k,i), fun _ _ h => congrArg Prod.snd h⟩

theorem linearIndices_mem {n r k i : ℕ} :
    (k,i) ∈ linearIndices n r ↔ 1 ≤ k ∧ k ≤ (n-1)/r ∧ i < n-k*r := by
  unfold linearIndices
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
  change (∃ j, (1 ≤ j ∧ j ≤ (n-1)/r) ∧ ∃ x, x < n-j*r ∧ (j,x) = (k,i)) ↔ _
  constructor
  · rintro ⟨j, hj, x, hx, h⟩
    cases h
    exact ⟨hj.1,hj.2,hx⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨k,⟨h₁,h₂⟩,i,h₃,rfl⟩

theorem sum_linearIndices (n r : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ linearIndices n r, f p.1) =
    ∑ k ∈ Finset.Icc 1 ((n-1)/r), (n-k*r : ℕ) • f k := by
  classical
  unfold linearIndices
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_map]
    change (∑ _ ∈ Finset.range (n-k*r), f k) = _
    simp
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_,_,h⟩ := Finset.mem_map.mp hp
    obtain ⟨_,_,h'⟩ := Finset.mem_map.mp hq
    exact hjk ((congrArg Prod.fst h).trans (congrArg Prod.fst h').symm)

theorem sum_turan_gaps {n r : ℕ} (hr : 0 < r) (f : ℕ → ℝ) :
    (∑ p ∈ increasingMissing (SimpleGraph.turanGraph n r), f (p.2.val-p.1.val)) =
    ∑ k ∈ Finset.Icc 1 ((n-1)/r), ((n-k*r : ℕ) : ℝ) * f (k*r) := by
  classical
  calc
    _ = ∑ p ∈ linearIndices n r, f (p.1*r) := by
      refine Finset.sum_bij (s := increasingMissing (SimpleGraph.turanGraph n r))
        (t := linearIndices n r) (fun p _ => ((p.2.val-p.1.val)/r,p.1.val)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hlt, hm⟩ := (increasingMissing_mem _ _).mp hp
        change p.1.val < p.2.val at hlt
        have hmod : p.1.val % r = p.2.val % r := by simpa [SimpleGraph.turanGraph_adj] using hm
        have hd := (Nat.modEq_iff_dvd' hlt.le).mp hmod
        have hk := Nat.div_mul_cancel hd
        have hpos : 1 ≤ (p.2.val-p.1.val)/r := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro hz
          rw [hz, Nat.zero_mul] at hk
          omega
        have hj := p.2.isLt
        refine linearIndices_mem.mpr ⟨hpos, (Nat.le_div_iff_mul_le hr).mpr ?_, ?_⟩
        · rw [hk]; omega
        · rw [hk]; omega
      · intro p hp q hq h
        obtain ⟨hlt, hm⟩ := (increasingMissing_mem _ _).mp hp
        obtain ⟨hlt', hm'⟩ := (increasingMissing_mem _ _).mp hq
        change p.1.val < p.2.val at hlt
        change q.1.val < q.2.val at hlt'
        have hmod : p.1.val % r = p.2.val % r := by simpa [SimpleGraph.turanGraph_adj] using hm
        have hmod' : q.1.val % r = q.2.val % r := by simpa [SimpleGraph.turanGraph_adj] using hm'
        have hk := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hlt.le).mp hmod)
        have hk' := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hlt'.le).mp hmod')
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        dsimp at h₁ h₂
        rw [h₁, hk'] at hk
        exact Prod.ext (Fin.ext h₂) (Fin.ext (by omega))
      · rintro ⟨k,i⟩ hp
        obtain ⟨hk, _, hi⟩ := linearIndices_mem.mp hp
        have hd : 0 < k*r := Nat.mul_pos (by omega) hr
        let x : Fin n := ⟨i, by omega⟩
        let y : Fin n := ⟨i+k*r, by omega⟩
        have hxy : x.val < y.val := by change i < i+k*r; omega
        have hdvd : r ∣ y.val-x.val := by
          change r ∣ i+k*r-i
          rw [Nat.add_sub_cancel_left]
          exact dvd_mul_left _ _
        have hm : ¬ (SimpleGraph.turanGraph n r).Adj x y := by
          simp only [SimpleGraph.turanGraph_adj, not_ne_iff]
          exact (Nat.modEq_iff_dvd' hxy.le).mpr hdvd
        refine ⟨(x,y), (increasingMissing_mem _ _).mpr ⟨hxy,hm⟩, ?_⟩
        change ((i+k*r-i)/r,i) = (k,i)
        rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr]
      · intro p hp
        obtain ⟨hlt, hm⟩ := (increasingMissing_mem _ _).mp hp
        change p.1.val < p.2.val at hlt
        have hmod : p.1.val % r = p.2.val % r := by simpa [SimpleGraph.turanGraph_adj] using hm
        have hk := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hlt.le).mp hmod)
        dsimp
        rw [hk]
    _ = _ := by
      rw [sum_linearIndices n r (fun k => f (k*r))]
      simp only [nsmul_eq_mul]

theorem exact_linear_value {n r : ℕ} (hr : 0 < r) :
    linearEnergy (SimpleGraph.turanGraph n r) =
    ∑ k ∈ Finset.Icc 1 ((n-1)/r), ((n-k*r : ℕ) : ℝ) * harmonic (k*r) := by
  rw [linear_as_sum]
  exact sum_turan_gaps hr harmonic

#print axioms exact_linear_value
end OSP.HarmonicTuran
