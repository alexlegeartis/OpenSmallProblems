import CyclicWeights

open scoped BigOperators
namespace OSP.HarmonicTuran

def shift (n s t : ℕ) := if s+t < n then s+t else s+t-n

theorem shift_lt {n s t : ℕ} (hs : s < n) (ht : t < n) :
    shift n s t < n := by unfold shift; split <;> omega

theorem shift_offset {n s x : ℕ} (hs : s < n) (hx : x < n) :
    shift n s (circularOffset n s x) = x := by unfold shift circularOffset; split <;> split <;> omega

theorem offset_shift {n s t : ℕ} (hs : s < n) (ht : t < n) :
    circularOffset n s (shift n s t) = t := by unfold shift circularOffset; split <;> split <;> omega

theorem shift_modEq {n r s t : ℕ} (hd : r ∣ n) :
    shift n s t % r = (s+t) % r := by
  unfold shift
  split
  · rfl
  · rename_i h
    exact (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr (by
      have hh : s+t-(s+t-n) = n := by omega
      rwa [hh])

abbrev cycleWindow {n : ℕ} (s : Fin n) (L : ℕ) :=
  { x : Fin n // circularOffset n s.val x.val < L }

def cycleWindowEquiv {n L : ℕ} (hL : L ≤ n) (s : Fin n) : Fin L ≃ cycleWindow s L where
  toFun i := ⟨⟨shift n s.val i.val, shift_lt s.isLt (lt_of_lt_of_le i.isLt hL)⟩,
    by simp [offset_shift s.isLt (lt_of_lt_of_le i.isLt hL), i.isLt]⟩
  invFun x := ⟨circularOffset n s.val x.val.val, x.prop⟩
  left_inv i := Fin.ext (offset_shift s.isLt (lt_of_lt_of_le i.isLt hL))
  right_inv x := Subtype.ext (Fin.ext (shift_offset s.isLt x.val.isLt))

noncomputable def cycleCropMissing {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) (L : ℕ) :
    Finset (Fin n × Fin n) := by
  classical
  exact (increasingMissing G).filter fun p =>
    circularOffset n s.val p.1.val < L ∧ circularOffset n s.val p.2.val < L


theorem missing_card_comap {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (e : V ≃ W) (G : SimpleGraph W) :
    (increasingMissing (G.comap e)).card = (increasingMissing G).card := by
  classical
  have ha := increasing_partition (G.comap e)
  have hb := increasing_partition G
  rw [increasingEdges_card, increasingEdges_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at ha hb
  have he := (SimpleGraph.Iso.comap e G).card_edgeFinset_eq
  rw [he, Fintype.card_congr e] at ha
  omega

def cycleEmbedding {n L : ℕ} (hL : L ≤ n) (s : Fin n) : Fin L ↪ Fin n :=
  (cycleWindowEquiv hL s).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem cycleCrop_card {n L : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) (hL : L ≤ n) :
    (increasingMissing (G.comap (cycleEmbedding hL s))).card = (cycleCropMissing G s L).card := by
  classical
  let W := cycleWindow s L
  let H : SimpleGraph W := G.comap Subtype.val
  change (increasingMissing (H.comap (cycleWindowEquiv hL s))).card = _
  rw [missing_card_comap]
  refine Finset.card_bij (s := increasingMissing H) (t := cycleCropMissing G s L)
    (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hlt, hn⟩ := (increasingMissing_mem _ _).mp hp
    unfold cycleCropMissing
    exact Finset.mem_filter.mpr ⟨(increasingMissing_mem _ _).mpr ⟨hlt,hn⟩, p.1.prop,p.2.prop⟩
  · intro p _ q _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · rintro ⟨i,j⟩ hp
    unfold cycleCropMissing at hp
    obtain ⟨hm, hi,hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlt,hn⟩ := (increasingMissing_mem _ _).mp hm
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),(increasingMissing_mem _ _).mpr ⟨hlt,hn⟩,rfl⟩

theorem cycleCrop_bound {n L r : ℕ} (hr : 0 < r) (hd : r ∣ n) (hL : L ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r+1)) (s : Fin n) :
    (cycleCropMissing (SimpleGraph.turanGraph n r) s L).card ≤ (cycleCropMissing G s L).card := by
  classical
  rw [← cycleCrop_card _ _ hL, ← cycleCrop_card _ _ hL]
  have he : (SimpleGraph.turanGraph n r).comap (cycleEmbedding hL s) =
      SimpleGraph.turanGraph L r := by
    ext x y
    change (shift n s.val x.val % r ≠ shift n s.val y.val % r) ↔ x.val % r ≠ y.val % r
    rw [shift_modEq hd, shift_modEq hd]
    exact not_congr (modEq_shift r s.val x.val y.val)
  rw [he]
  apply missing_turan_bound hr
  apply SimpleGraph.CliqueFree.comap _ hG
  exact (SimpleGraph.Embedding.comap _ _).isContained

#print axioms cycleCrop_bound
end OSP.HarmonicTuran
