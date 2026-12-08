import LinearValue

open scoped BigOperators
namespace OSP.HarmonicTuran

def circularOffset (n s x : ℕ) : ℕ := if s ≤ x then x-s else n-(s-x)

theorem circularOffset_lt {n s x : ℕ} (hs : s < n) (hx : x < n) :
    circularOffset n s x < n := by
  unfold circularOffset
  split <;> omega

theorem circularOffset_injective {n x s t : ℕ} (_hx : x < n) (hs : s < n) (ht : t < n)
    (h : circularOffset n s x = circularOffset n t x) : s = t := by
  unfold circularOffset at h
  split at h <;> split at h <;> omega

def startAt {n : ℕ} (x t : Fin n) : Fin n :=
  ⟨circularOffset n t.val x.val, circularOffset_lt t.isLt x.isLt⟩

theorem startAt_inv {n : ℕ} (x t : Fin n) :
    circularOffset n (startAt x t).val x.val = t.val := by
  have hx := x.isLt
  have ht := t.isLt
  change circularOffset n (circularOffset n t.val x.val) x.val = t.val
  unfold circularOffset
  split <;> split <;> omega

def startAtEquiv {n : ℕ} (x : Fin n) : Fin n ≃ Fin n where
  toFun := startAt x
  invFun := startAt x
  left_inv t := Fin.ext (startAt_inv x t)
  right_inv t := Fin.ext (startAt_inv x t)

theorem circularOffset_pair {n s i j : ℕ} (hs : s < n) (hij : i < j) (hj : j < n) :
    circularOffset n s j =
      if circularOffset n s i + (j-i) < n then circularOffset n s i + (j-i)
      else circularOffset n s i + (j-i)-n := by
  unfold circularOffset
  split <;> split <;> split <;> omega

def cyclicDistance {n : ℕ} (i j : Fin n) : ℕ :=
  min (j.val-i.val) (n-(j.val-i.val))

theorem pair_inside_iff {n s i j L : ℕ} (hs : s < n) (hij : i < j) (hj : j < n)
    (hL : L ≤ n/2) :
    (circularOffset n s i < L ∧ circularOffset n s j < L) ↔
      (if j-i ≤ n-(j-i) then circularOffset n s i < L-(j-i)
       else n-(j-i) ≤ circularOffset n s i ∧ circularOffset n s i < L) := by
  rw [circularOffset_pair hs hij hj]
  split <;> split <;> omega


def starts {n : ℕ} (i j : Fin n) (L : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s => circularOffset n s.val i.val < L ∧ circularOffset n s.val j.val < L

theorem starts_card {n L : ℕ} (i j : Fin n) (hij : i < j) (hL : L ≤ n/2) :
    (starts i j L).card = L-cyclicDistance i j := by
  let d := j.val-i.val
  let a := if d ≤ n-d then 0 else n-d
  let b := if d ≤ n-d then L-d else L
  have hb : b ≤ n := by dsimp [b]; split <;> omega
  have hcond (s : Fin n) :
      s ∈ starts i j L ↔ (startAt i s).val ∈ Finset.Ico a b := by
    simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    have h := pair_inside_iff s.isLt hij j.isLt hL
    rw [h]
    change (if d ≤ n-d then circularOffset n s.val i.val < L-d
      else n-d ≤ circularOffset n s.val i.val ∧ circularOffset n s.val i.val < L) ↔
      a ≤ circularOffset n s.val i.val ∧ circularOffset n s.val i.val < b
    dsimp [a,b]
    by_cases hd : d ≤ n-d <;> simp [hd]
  have hc : (starts i j L).card = (Finset.Ico a b).card := by
    refine Finset.card_bij (fun s _ => (startAt i s).val) ?_ ?_ ?_
    · intro s hs
      exact (hcond s).mp hs
    · intro s _ t _ he
      exact (startAtEquiv i).injective (Fin.ext he)
    · intro t ht
      have ht' := (Finset.mem_Ico.mp ht).2
      let x : Fin n := ⟨t, by omega⟩
      let s := startAt i x
      have hs : (startAt i s).val = t := startAt_inv i x
      exact ⟨s,(hcond s).mpr (hs ▸ ht),hs⟩
  rw [hc, Nat.card_Ico]
  change b-a = L-min d (n-d)
  dsimp [a,b]
  by_cases hd : d ≤ n-d
  · simp [hd]
  · simp [hd, min_eq_right (Nat.le_of_not_ge hd)]

#print axioms startAtEquiv
#print axioms pair_inside_iff
#print axioms starts_card
end OSP.HarmonicTuran
