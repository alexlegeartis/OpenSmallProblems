import AcuteInitial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
open scoped BigOperators
namespace OSP.Borsuk

def wordSign (b : Bool) : ℝ := if b then -1 else 1

theorem wordSign_sq (b : Bool) : (wordSign b)^2=1 := by cases b <;> norm_num [wordSign]

theorem wordSign_injective : Function.Injective wordSign := by
  intro a b h
  cases a <;> cases b <;> norm_num [wordSign] at *

def EvenWord (m : ℕ) := {s : Fin m → Bool // (∏ j, wordSign (s j)) = 1}

noncomputable instance (m : ℕ) : Fintype (EvenWord m) :=
  by
    classical
    unfold EvenWord
    infer_instance

theorem even_word_bound (m : ℕ) (hm : 0 < m) :
    Fintype.card (EvenWord m) ≤ 2^(m-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let f (s : EvenWord (n+1)) (j : Fin n) := s.1 j.castSucc
  have hf : Function.Injective f := by
    intro x y he
    have he' (j : Fin n) : x.1 j.castSucc = y.1 j.castSucc := congrFun he j
    have hx := x.2
    have hy := y.2
    rw [Fin.prod_univ_castSucc] at hx hy
    have hh : (∏ i : Fin n, wordSign (x.1 i.castSucc)) = ∏ i : Fin n, wordSign (y.1 i.castSucc) :=
      Finset.prod_congr rfl (fun i _ => congrArg wordSign (he' i))
    rw [hh] at hx
    have hn : (∏ i : Fin n, wordSign (y.1 i.castSucc)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => by cases h : y.1 i.castSucc <;> norm_num [h,wordSign])
    have heL := wordSign_injective (mul_left_cancel₀ hn (hx.trans hy.symm))
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => exact heL
    | cast j => exact he' j
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun] using h

theorem signedWord {m : ℕ} {ε : Fin m → ℝ} (hε : ∀ i, (ε i)^2 = 1) (hp : (∏ i, ε i)=1) :
    ∃ w : EvenWord m, (fun i => wordSign (w.1 i))=ε := by
  classical
  let b (i : Fin m) : Bool := decide (ε i = -1)
  have he (i : Fin m) : wordSign (b i) = ε i := by
    rcases sq_eq_one_iff.mp (hε i) with hi|hi <;> norm_num [b,hi,wordSign]
  exact ⟨⟨b,by simp_rw [he]; exact hp⟩,funext he⟩

abbrev AcuteLabel (m : ℕ) := (Fin m × Bool) ⊕ EvenWord m

theorem acute_label_card_bound (m : ℕ) (hm : 0 < m) :
    Fintype.card (AcuteLabel m) ≤ 2*m+2^(m-1) := by
  have h := even_word_bound m hm
  simp [AcuteLabel]
  omega

def acuteLabelSet {m : ℕ} (l : AcuteLabel m) : Set (Fin m → ℝ) :=
  match l with
  | Sum.inl (j,b) => {x | CircularAxis j (elementaryAxisFrame j (wordSign b) x)}
  | Sum.inr e => {x | RetainedCorner (signedFrame (fun j => wordSign (e.1 j)) x)}

theorem acute_label_closed {m : ℕ} (l : AcuteLabel m) : IsClosed (acuteLabelSet l) := by
  cases l with
  | inl x =>
    obtain ⟨j,b⟩ := x
    exact (circular_closed j).preimage (signedFrame_continuous _)
  | inr x => exact (retained_closed m).preimage (signedFrame_continuous _)

theorem acute_label_acute {m : ℕ} (l : AcuteLabel m) {x y : Fin m → ℝ}
    (hx : x ∈ acuteLabelSet l) (hy : y ∈ acuteLabelSet l) : 0 ≤ coordinatesDot x y := by
  cases l with
  | inl l =>
    obtain ⟨j,b⟩ := l
    let ε (i : Fin m) := if i=j then wordSign b else 1
    have hε (i : Fin m) : (ε i)^2=1 := by by_cases h : i=j <;> simp [ε,h,wordSign_sq]
    have h := circular_axis_acute (show CircularAxis j (signedFrame ε x) from hx)
      (show CircularAxis j (signedFrame ε y) from hy)
    rwa [signedFrame_dot hε] at h
  | inr e =>
    have h := retained_corner_acute (show RetainedCorner (signedFrame (fun j => wordSign (e.1 j)) x) from hx)
      (show RetainedCorner (signedFrame (fun j => wordSign (e.1 j)) y) from hy)
    rwa [signedFrame_dot (fun i => wordSign_sq (e.1 i))] at h

theorem acute_cover_ge_seven {m : ℕ} (hm : 7 ≤ m) (x : Fin m → ℝ) :
    ∃ l : AcuteLabel m, x ∈ acuteLabelSet l := by
  rcases initial_axis_or_corner (by omega : 5 ≤ m) x with h|h
  · obtain ⟨j,s,h,hh⟩ := h
    rcases h with rfl|rfl
    · exact ⟨Sum.inl (j,false),hh⟩
    · exact ⟨Sum.inl (j,true),hh⟩
  · obtain ⟨ε,hs,he,hvalid⟩ := h
    rcases angular_transfer_coverage hm hs hvalid with hR|hC
    · obtain ⟨w,hw⟩ := signedWord hs he
      refine ⟨Sum.inr w,?_⟩
      change RetainedCorner (signedFrame (fun i => wordSign (w.1 i)) x)
      rwa [hw]
    · obtain ⟨j,hj⟩ := hC
      rcases sq_eq_one_iff.mp (hs j) with h|h
      · refine ⟨Sum.inl (j,false),?_⟩
        change CircularAxis j (elementaryAxisFrame j 1 x)
        rwa [h] at hj
      · refine ⟨Sum.inl (j,true),?_⟩
        change CircularAxis j (elementaryAxisFrame j (-1) x)
        rwa [h] at hj

#print axioms acute_cover_ge_seven
#print axioms acute_label_acute
#print axioms acute_label_closed
#print axioms acute_label_card_bound
end OSP.Borsuk
