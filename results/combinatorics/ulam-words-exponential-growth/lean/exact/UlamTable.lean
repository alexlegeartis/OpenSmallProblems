import UlamCore

namespace OSP.UlamExact

abbrev Table := Array Nat
def tab (t : Table) (i k : ℕ) : Bool :=
  (t.getD i 0).testBit k

def tabCut (w : Word) (t : Table) (i k j : ℕ) : Bool :=
  tab t i (k-j) && tab t (i+(k-j)) j &&
    (if k-j = j then decide (slice w i (k-j) ≠ slice w (i+(k-j)) j) else true)

def score (w : Word) (t : Table) (i k : ℕ) : Bool :=
  if k=1 then true else
    decide (((List.range (k-1)).countP (fun j => tabCut w t i k (j+1))) = 1)

def checkRows (w : Word) (t : Table) (lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun i =>
    (List.range (min 21 (w.length-i+1))).all fun k => tab t i k == score w t i k


theorem join_rows {w : Word} {t : Table} {l m r : ℕ}
    (hl : l ≤ m) (hr : m ≤ r)
    (h1 : checkRows w t l m = true) (h2 : checkRows w t m r = true) :
    checkRows w t l r = true := by
  unfold checkRows at *
  have he : List.range' l (r-l) = List.range' l (m-l) ++ List.range' m (r-m) := by
    have ha := List.range'_append_1 (s := l) (m := m-l) (n := r-m)
    rw [show l+(m-l)=m by omega, show m-l+(r-m)=r-l by omega] at ha
    exact ha.symm
  simp only [he,List.all_append,h1,h2,Bool.and_self]

theorem rows_valid {w : Word} {t : Table}
    (h : checkRows w t 0 (w.length+1) = true) (i k : ℕ)
    (hik : i+k ≤ w.length) (h20 : k ≤ 20) : tab t i k = score w t i k := by
  unfold checkRows at h
  rw [List.all_eq_true] at h
  have hrow := h i (List.mem_range'_1.mpr (by omega))
  rw [List.all_eq_true] at hrow
  exact beq_iff_eq.mp (hrow k (List.mem_range.mpr (by omega)))

theorem rows_sound {w : Word} {t : Table}
    (h : ∀ i k : ℕ, i+k ≤ w.length → k ≤ 20 → tab t i k = score w t i k)
    (i k : ℕ) (hk : i+k ≤ w.length) (h20 : k ≤ 20) : tab t i k = ulam (slice w i k) := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rw [h i k hk h20, ulam_rule, full_slice_length w hk]
    unfold score
    congr 2
    apply congrArg (· = 1)
    unfold countCuts
    rw [full_slice_length w hk]
    apply List.countP_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    unfold tabCut atCut cut
    rw [full_slice_length w hk]
    dsimp only
    rw [take_slice _ _ _ _ (by omega), drop_slice]
    rw [ih _ (by omega) i (by omega) (by omega), ih _ (by omega)
      (i+(k-(j+1))) (by omega) (by omega)]
    rw [show k-(k-(j+1)) = j+1 by omega]
    by_cases he : k-(j+1) = j+1
    · rw [if_pos he]
      have bb (a b c : Bool) : (a && b && c) = (c && a && b) := by
        cases a <;> cases b <;> cases c <;> decide
      rw [bb]
    · have hne : slice w i (k-(j+1)) ≠ slice w (i+(k-(j+1))) (j+1) := by
        intro hh
        exact he ((full_slice_length w (by omega)).symm.trans
          ((congrArg List.length hh).trans (full_slice_length w (by omega))))
      rw [if_neg he]
      simp [hne]

theorem table_sound {w : Word} {t : Table}
    (h : checkRows w t 0 (w.length+1) = true)
    (i k : ℕ) (hk : i+k ≤ w.length) (h20 : k ≤ 20) : tab t i k = ulam (slice w i k) :=
  rows_sound (rows_valid h) i k hk h20
#print axioms table_sound

def checkSafe (w : Word) (t : Table) : Bool :=
  (List.range w.length).all (fun fromZero =>
    (List.range 10).all (fun k =>
      if fromZero+1+(11+k) ≤ w.length then !tab t (fromZero+1) (11+k) else true))

theorem cert_safe {w : Word} {t : Table} (ht : checkRows w t 0 (w.length+1) = true)
    (hs : checkSafe w t = true) : Safe w := by
  intro i k hi hk hk' hlen
  unfold checkSafe at hs
  rw [List.all_eq_true] at hs
  have hrow := hs (i-1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hrow
  have h := hrow (k-11) (List.mem_range.mpr (by omega))
  rw [show i-1+1=i by omega, show 11+(k-11)=k by omega, if_pos hlen,
    table_sound ht i k hlen hk'] at h
  simpa using h


def scorePrefix (w : Word) (t : Table) (k : ℕ) : Bool :=
  decide (((List.range 10).countP (fun j => tabCut w t 0 k (j+1))) = 1)
def checkPrefRange (w : Word) (t : Table) (l r : ℕ) : Bool :=
  (List.range' l (r-l)).all fun k =>
    if 21 ≤ k then tab t 0 k == scorePrefix w t k else true


def checkPrefixes (w : Word) (t : Table) : Bool := checkPrefRange w t 0 (w.length+1)
theorem join_pref {w : Word} {t : Table} {l m r : ℕ}
    (hl : l ≤ m) (hr : m ≤ r)
    (h1 : checkPrefRange w t l m = true) (h2 : checkPrefRange w t m r = true) :
    checkPrefRange w t l r = true := by
  unfold checkPrefRange at *
  have he : List.range' l (r-l) = List.range' l (m-l) ++ List.range' m (r-m) := by
    have ha := List.range'_append_1 (s := l) (m := m-l) (n := r-m)
    rw [show l+(m-l)=m by omega, show m-l+(r-m)=r-l by omega] at ha
    exact ha.symm
  simp only [he,List.all_append,h1,h2,Bool.and_self]

theorem prefix_table_sound {w : Word} {t : Table}
    (ht : checkRows w t 0 (w.length+1) = true) (hs : Safe w)
    (hp : checkPrefixes w t = true) (k : ℕ) (hk : k ≤ w.length) :
    tab t 0 k = ulam (w.take k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hsmall : k ≤ 20
    · simpa [slice] using table_sound ht 0 k (by omega) hsmall
    · have hkl : (w.take k).length=k := by rw [List.length_take]; omega
      have htail : Safe (w.take k) := by
        apply safe_of_append (w.take k) (w.drop k)
        rwa [List.take_append_drop]
      unfold checkPrefixes checkPrefRange at hp
      rw [List.all_eq_true] at hp
      have hh := hp k (List.mem_range'_1.mpr (by omega))
      rw [if_pos (by omega)] at hh
      rw [beq_iff_eq.mp hh, scorePrefix, ulam_rule (w.take k), if_neg (by omega),
        count_short _ (by omega) htail]
      apply congrArg (fun n : ℕ => decide (n=1))
      apply List.countP_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      unfold tabCut atCut cut
      rw [hkl]
      dsimp only
      rw [Nat.zero_add]
      rw [if_neg (by omega : k-(j+1) ≠ j+1), Bool.and_true,
        ih _ (by omega) (by omega),
        table_sound ht (k-(j+1)) (j+1) (by omega) (by omega), List.take_take, Nat.min_eq_left (by omega),
        List.drop_take]
      rw [show k-(k-(j+1))=j+1 by omega]
      have hne : w.take (k-(j+1)) ≠ slice w (k-(j+1)) (j+1) := by
        intro he
        have hl := congrArg List.length he
        rw [List.length_take, full_slice_length w (by omega)] at hl
        omega
      simp [slice] at hne ⊢
      intro _ _
      exact hne

def signature (w : Word) (t : Table) : List Bool :=
  (List.range 10).map fun k => tab t 0 (w.length-k)

structure Certified (w : Word) where
  table : Table
  rows : checkRows w table 0 (w.length+1) = true
  safety : checkSafe w table = true
  prefixes : checkPrefixes w table = true

theorem Certified.safe {w : Word} (h : Certified w) : Safe w := cert_safe h.rows h.safety

theorem Certified.tab_pref {w : Word} (h : Certified w) (k : ℕ) :
    tab h.table 0 (w.length-k) = ulam (prefDrop w k) := by
  exact prefix_table_sound h.rows h.safe h.prefixes (w.length-k) (by omega)

theorem Certified.ulam_true {w : Word} (h : Certified w)
    (hu : tab h.table 0 w.length = true) : ulam w = true := by
  have hh := h.tab_pref 0
  have hz : prefDrop w 0 = w := by unfold prefDrop; simp
  rw [hz,Nat.sub_zero,hu] at hh
  exact hh.symm

theorem Certified.same {w v : Word} (hw : Certified w) (hv : Certified v)
    (hlw : 20 ≤ w.length) (hlv : 20 ≤ v.length)
    (hs : ending w 19 = ending v 19)
    (hf : signature w hw.table = signature v hv.table) : SameState w v := by
  refine ⟨hlw,hlv,hw.safe,hv.safe,hs,?_⟩
  intro k hk
  rw [← hw.tab_pref, ← hv.tab_pref]
  unfold signature at hf
  exact (List.map_inj_left.mp hf) k (List.mem_range.mpr hk)

#print axioms Certified.same

end OSP.UlamExact
