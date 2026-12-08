import LinearTelescope
import GraphCounts

open scoped BigOperators
namespace OSP.HarmonicTuran

attribute [local instance] Classical.propDecidable

def linearIntervals (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range (n+1))).filter fun p => p.1+1 < p.2

abbrev LinearInterval (n : ℕ) := { p // p ∈ linearIntervals n }

theorem linearIntervals_mem {n : ℕ} {p : ℕ × ℕ} :
    p ∈ linearIntervals n ↔ p.1+1 < p.2 ∧ p.2 ≤ n := by
  simp only [linearIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

def linearContains {n : ℕ} (p : LinearInterval n) (e : Fin n × Fin n) : Prop :=
  p.val.1 ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < p.val.2

noncomputable def linearCoefficient {n : ℕ} (p : LinearInterval n) : ℝ :=
  intervalCoeff (boundary n harmonic) p.val.1 p.val.2

theorem linearCoefficient_pos {n : ℕ} (p : LinearInterval n) :
    0 < linearCoefficient p :=
  harmonic_boundary_pos (linearIntervals_mem.mp p.prop).1 (linearIntervals_mem.mp p.prop).2

theorem linear_weight_eq {n : ℕ} (e : Fin n × Fin n) :
    (∑ p : LinearInterval n, if linearContains p e then linearCoefficient p else 0) =
      if e.1 < e.2 then harmonic (e.2.val-e.1.val) else 0 := by
  classical
  by_cases h : e.1 < e.2
  · have hh : e.1.val < e.2.val := h
    rw [if_pos h]
    let inside : ℕ × ℕ → Prop := fun p => p.1 ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < p.2
    let f : ℕ × ℕ → ℝ := fun p => intervalCoeff (boundary n harmonic) p.1 p.2
    have lhs : (∑ p : LinearInterval n, if linearContains p e then linearCoefficient p else 0) =
        ∑ p ∈ (linearIntervals n).filter inside, f p := by
      rw [Finset.sum_filter, Finset.sum_subtype (linearIntervals n) (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : inside p.val
      · have hp' : linearContains p e := hp
        rw [if_pos hp, if_pos hp']
        rfl
      · have hp' : ¬ linearContains p e := hp
        rw [if_neg hp, if_neg hp']
    rw [lhs]
    have he : (linearIntervals n).filter
         (fun p => p.1 ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < p.2) =
        Finset.range (e.1.val+1) ×ˢ Finset.Icc (e.2.val+1) n := by
      ext p
      simp only [Finset.mem_filter, linearIntervals_mem, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc, h, true_and]
      omega
    change (∑ p ∈ (linearIntervals n).filter
      (fun p => p.1 ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < p.2),
      intervalCoeff (boundary n harmonic) p.1 p.2) = _
    rw [he, Finset.sum_product]
    rw [reconstruct_weight (boundary n harmonic) n e.1.val e.2.val (by have := e.2.isLt; omega)]
    · simp [boundary, show ¬ n < e.2.val+1 by have := e.2.isLt; omega,
        show e.2.val+1-(e.1.val+1)=e.2.val-e.1.val by omega]
    · intro b; simp [boundary]
    · intro a; simp [boundary]
  · simp [linearContains, h]

noncomputable def linearEnergy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ e : Fin n × Fin n, if e.1 < e.2 ∧ ¬ G.Adj e.1 e.2 then
    harmonic (e.2.val-e.1.val) else 0

theorem linear_energy_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    linearEnergy G =
    energy (fun e => ∑ p : LinearInterval n, if linearContains p e then linearCoefficient p else 0)
      (fun e => ¬ G.Adj e.1 e.2) := by
  classical
  unfold linearEnergy energy
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [linear_weight_eq]
  by_cases h : e.1 < e.2 <;> by_cases he : G.Adj e.1 e.2 <;> simp [h,he]

theorem linear_count_eq {n : ℕ} (G : SimpleGraph (Fin n)) (p : LinearInterval n) :
    intervalCount linearContains (fun e => ¬ G.Adj e.1 e.2) p =
      ((croppedMissing G p.val.1 p.val.2).card : ℝ) := by
  classical
  unfold intervalCount croppedMissing increasingMissing
  simp only [Finset.filter_filter]
  let pred : Fin n × Fin n → Prop := fun x => linearContains p x ∧ ¬ G.Adj x.1 x.2
  calc
    _ = ∑ x : Fin n × Fin n, if pred x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : pred x
      · have ht : linearContains p x ∧ ¬ G.Adj x.1 x.2 := hx
        rw [if_pos hx, if_pos ht]
      · have ht : ¬ (linearContains p x ∧ ¬ G.Adj x.1 x.2) := hx
        rw [if_neg hx, if_neg ht]
    _ = ((Finset.univ.filter pred).card : ℝ) := Finset.sum_boole _ _
    _ = _ := by
      congr 2
      ext e
      have hleft : e ∈ Finset.univ.filter pred ↔ pred e := ⟨
        fun he => (Finset.mem_filter.mp he).2,
        fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      rw [hleft]
      simp only [pred, linearContains, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto

theorem actual_linear_minimum {n r : ℕ} (hr : 0 < r) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree (r+1)) :
    linearEnergy (SimpleGraph.turanGraph n r) ≤ linearEnergy G := by
  rw [linear_energy_eq, linear_energy_eq]
  apply minimizes _ _ _ _ linearCoefficient_pos
  intro p
  rw [linear_count_eq, linear_count_eq]
  exact_mod_cast cropped_bound hr (linearIntervals_mem.mp p.prop).2 G hG


def endpointEmbedding (n : ℕ) : (Fin n × Fin n) ↪ (ℕ × ℕ) where
  toFun p := (p.1.val,p.2.val)
  inj' := by
    intro p q h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def missingNat {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ × ℕ) : Prop :=
  ∃ (hi : p.1 < n) (hj : p.2 < n), ¬ G.Adj ⟨p.1,hi⟩ ⟨p.2,hj⟩

theorem missingNat_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    missingNat G (i.val,j.val) ↔ ¬G.Adj i j := by
  constructor
  · intro ⟨_,_,h⟩; exact h
  · intro h; exact ⟨i.isLt, j.isLt, h⟩

theorem count_transfer {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) :
    linearCount (Finset.univ.map (endpointEmbedding n)) (missingNat G) a b =
    ∑ e : Fin n × Fin n, if (a ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < b) ∧ ¬G.Adj e.1 e.2
      then 1 else 0 := by
  unfold linearCount
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have h : ((a ≤ i.val ∧ i < j ∧ j.val < b) ∧ ¬G.Adj i j) ↔
      ((a ≤ i.val ∧ i.val < j.val ∧ j.val < b) ∧ missingNat G (i.val,j.val)) := by
    rw [missingNat_iff]
    rfl
  by_cases hh : (a ≤ i.val ∧ i < j ∧ j.val < b) ∧ ¬G.Adj i j
  · rw [if_pos hh]; exact if_pos (h.mp hh)
  · rw [if_neg hh]; exact if_neg (fun hn => hh (h.mpr hn))

theorem actual_linear_unique {n r : ℕ} (hr : 0 < r) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree (r+1))
    (he : linearEnergy G = linearEnergy (SimpleGraph.turanGraph n r)) :
    G = SimpleGraph.turanGraph n r := by
  let T := SimpleGraph.turanGraph n r
  change linearEnergy G = linearEnergy T at he
  rw [linear_energy_eq, linear_energy_eq] at he
  have hc : ∀ p : LinearInterval n, intervalCount linearContains (fun e => ¬T.Adj e.1 e.2) p =
      intervalCount linearContains (fun e => ¬G.Adj e.1 e.2) p := by
    apply equal_counts _ _ _ _ linearCoefficient_pos _ he.symm
    intro p
    rw [linear_count_eq, linear_count_eq]
    exact_mod_cast cropped_bound hr (linearIntervals_mem.mp p.prop).2 G hG
  let E := Finset.univ.map (endpointEmbedding n)
  have hc' (a b : ℕ) (hb : b ≤ n) : linearCount E (missingNat T) a b =
      linearCount E (missingNat G) a b := by
    rw [count_transfer, count_transfer]
    by_cases hab : a+1 < b
    · let p : LinearInterval n := ⟨(a,b),linearIntervals_mem.mpr ⟨hab,hb⟩⟩
      have bridge (H : SimpleGraph (Fin n)) :
          intervalCount linearContains (fun e => ¬H.Adj e.1 e.2) p =
          ∑ e : Fin n × Fin n, if (a ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < b) ∧ ¬H.Adj e.1 e.2
            then 1 else 0 := by
        unfold intervalCount
        apply Finset.sum_congr rfl
        intro e _
        by_cases hp : (a ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < b) ∧ ¬H.Adj e.1 e.2
        · have hs : linearContains p e ∧ ¬H.Adj e.1 e.2 := hp
          rw [if_pos hp, if_pos hs]
        · have hs : ¬ (linearContains p e ∧ ¬H.Adj e.1 e.2) := hp
          rw [if_neg hp, if_neg hs]
      rw [← bridge G, ← bridge T]
      exact hc p
    · apply Finset.sum_congr rfl
      intro e _
      have hbad : ¬ (a ≤ e.1.val ∧ e.1 < e.2 ∧ e.2.val < b) := by
        intro ⟨hl,hm,hu⟩
        change e.1.val < e.2.val at hm
        omega
      simp [hbad]
  have hordered (i j : Fin n) (hij : i < j) : G.Adj i j ↔ T.Adj i j := by
    have hij' : i.val < j.val := hij
    have hj : j.val+1 ≤ n := j.isLt
    have hT := recover E (missingNat T) hij'
    have hG' := recover E (missingNat G) hij'
    rw [hc' _ _ hj, hc' _ _ hj, hc' _ _ (by omega), hc' _ _ (by omega), hG'] at hT
    have hm : (i.val,j.val) ∈ E :=
      Finset.mem_map.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    rw [missingNat_iff, missingNat_iff] at hT
    by_cases ht : T.Adj i j <;> by_cases hg : G.Adj i j <;> simp [hm,ht,hg] at hT ⊢
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hordered i j hij
  · subst j; simp
  · exact ⟨fun h => ((hordered j i hij).mp h.symm).symm,
      fun h => ((hordered j i hij).mpr h.symm).symm⟩

#print axioms actual_linear_minimum
#print axioms actual_linear_unique
end OSP.HarmonicTuran
