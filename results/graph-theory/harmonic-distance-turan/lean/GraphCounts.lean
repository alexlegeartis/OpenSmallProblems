import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.ModEq

open scoped BigOperators Sym2
namespace OSP.HarmonicTuran

variable {V : Type*} [Fintype V] [LinearOrder V]

noncomputable def increasingEdges (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

theorem increasingEdges_mem (G : SimpleGraph V) (p : V × V) :
    p ∈ increasingEdges G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  classical
  simp [increasingEdges]

theorem increasingEdges_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (increasingEdges G).card = G.edgeFinset.card := by
  classical
  refine Finset.card_bij (s := increasingEdges G) (t := G.edgeFinset) (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr ((increasingEdges_mem G p).mp hp).2
  · intro p hp q hq he
    have hp' := ((increasingEdges_mem G p).mp hp).1
    have hq' := ((increasingEdges_mem G q).mp hq).1
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · rw [h] at hp'
      exact (lt_asymm hp' hq').elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      have ha := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne ha.ne with h | h
      · exact ⟨(v,w), (increasingEdges_mem G (v,w)).mpr ⟨h, ha⟩, rfl⟩
      · exact ⟨(w,v), (increasingEdges_mem G (w,v)).mpr ⟨h, ha.symm⟩, Sym2.eq_swap⟩

noncomputable def increasingMissing (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ G.Adj p.1 p.2

theorem increasing_partition (G : SimpleGraph V) :
    (increasingEdges G).card + (increasingMissing G).card =
      (increasingEdges (⊤ : SimpleGraph V)).card := by
  classical
  have hh : increasingEdges (⊤ : SimpleGraph V) =
      (Finset.univ.filter (fun p : V × V => p.1 < p.2)) := by
    ext p
    simp [increasingEdges]; exact ne_of_lt
  rw [hh]
  simpa [increasingEdges, increasingMissing, Finset.filter_filter, and_comm] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun p : V × V => p.1 < p.2))
      (fun p => G.Adj p.1 p.2)

theorem missing_turan_bound {n r : ℕ} (hr : 0 < r) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree (r+1)) :
    (increasingMissing (SimpleGraph.turanGraph n r)).card ≤ (increasingMissing G).card := by
  classical
  have h := (SimpleGraph.isTuranMaximal_turanGraph (n := n) hr).2 hG
  rw [← increasingEdges_card, ← increasingEdges_card] at h
  have ha := increasing_partition G
  have hb := increasing_partition (SimpleGraph.turanGraph n r)
  omega

theorem modEq_shift (q a i j : ℕ) :
    (a+i) % q = (a+j) % q ↔ i % q = j % q :=
  ⟨Nat.ModEq.add_left_cancel' a, Nat.ModEq.add_left a⟩


theorem increasingMissing_mem (G : SimpleGraph V) (p : V × V) :
    p ∈ increasingMissing G ↔ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 := by
  classical
  simp [increasingMissing]

def linearEmbed {n a b : ℕ} (hb : b ≤ n) : Fin (b-a) ↪ Fin n where
  toFun i := ⟨a+i, by have := i.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; have h' := congrArg Fin.val h; dsimp at h'; omega

noncomputable def croppedMissing {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) :
    Finset (Fin n × Fin n) := by
  classical
  exact (increasingMissing G).filter fun p => a ≤ p.1.val ∧ p.2.val < b

theorem cropped_card {n a b : ℕ} (G : SimpleGraph (Fin n)) (hb : b ≤ n) :
    (increasingMissing (G.comap (linearEmbed (a := a) hb))).card = (croppedMissing G a b).card := by
  classical
  let e := linearEmbed (a := a) hb
  refine Finset.card_bij (s := increasingMissing (G.comap e)) (t := croppedMissing G a b)
    (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hlt, hn⟩ := (increasingMissing_mem _ _).mp hp
    unfold croppedMissing
    refine Finset.mem_filter.mpr ⟨(increasingMissing_mem _ _).mpr ⟨?_, hn⟩, ?_, ?_⟩
    · exact Nat.add_lt_add_left hlt a
    · change a ≤ a+p.1.val
      omega
    · change a+p.2.val < b
      have := p.2.isLt
      omega
  · intro p _ q _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · rintro ⟨i,j⟩ hp
    unfold croppedMissing at hp
    obtain ⟨hm, ha, hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlt, hn⟩ := (increasingMissing_mem _ _).mp hm
    change i.val < j.val at hlt
    change a ≤ i.val at ha
    change j.val < b at hj
    let x : Fin (b-a) := ⟨i.val-a, by omega⟩
    let y : Fin (b-a) := ⟨j.val-a, by omega⟩
    have hx : e x = i := Fin.ext (by change a+(i.val-a)=i.val; omega)
    have hy : e y = j := Fin.ext (by change a+(j.val-a)=j.val; omega)
    refine ⟨(x,y), (increasingMissing_mem _ _).mpr ⟨?_, ?_⟩, Prod.ext hx hy⟩
    · change i.val-a < j.val-a
      omega
    · change ¬ G.Adj (e x) (e y)
      rwa [hx, hy]

theorem cropped_bound {n a b r : ℕ} (hr : 0 < r) (hb : b ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree (r+1)) :
    (croppedMissing (SimpleGraph.turanGraph n r) a b).card ≤ (croppedMissing G a b).card := by
  classical
  rw [← cropped_card _ hb, ← cropped_card _ hb]
  have he : (SimpleGraph.turanGraph n r).comap (linearEmbed (a := a) hb) =
      SimpleGraph.turanGraph (b-a) r := by
    ext x y
    change ((a+x.val) % r ≠ (a+y.val) % r) ↔ x.val % r ≠ y.val % r
    exact not_congr (modEq_shift r a x.val y.val)
  rw [he]
  apply missing_turan_bound hr
  apply SimpleGraph.CliqueFree.comap _ hG
  exact (SimpleGraph.Embedding.comap _ _).isContained

#print axioms cropped_bound
end OSP.HarmonicTuran
