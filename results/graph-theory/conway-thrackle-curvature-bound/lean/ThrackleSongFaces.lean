import ThrackleRibbonCounts
import ThrackleRegular

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators
variable {V E F : Type*} [Fintype E] [DecidableEq V] {G : PlaneGraph V E} (R : Ribbon G F)

noncomputable def attachedSides (f : F) (l : ℕ) : ℕ :=
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  (Finset.univ.filter (fun j : ZMod (R.len f) => R.len (R.opposite ⟨f,j⟩) = l)).card

noncomputable abbrev hexSides (f : F) := R.attachedSides f 6
noncomputable abbrev octSides (f : F) := R.attachedSides f 8

noncomputable def faceU (f : F) : ℚ :=
  if 12 ≤ R.len f then charge (R.len f) (R.hexSides f) (R.octSides f) else 0

/-- The particular local side-count statements in the proof of Song's
Lemma 4. Each count is of actual face-side occurrences, not arbitrary labels. -/
structure SongFacialBounds [DecidableEq E] : Prop where
  atTwelve : ∀ f, R.len f = 12 → R.hexSides f = 0 ∧ R.octSides f ≤ 6
  regularChart : ∀ f, R.len f = 12 → R.octSides f = 6 → Nonempty (R.RegularChart f)
  atFourteen : ∀ f, R.len f = 14 →
    (R.hexSides f = 0 → R.octSides f ≤ 8) ∧ R.hexSides f ≤ 2 ∧
      (0 < R.hexSides f → 0 < R.octSides f → R.hexSides f + R.octSides f ≤ 6)
  atSixteen : ∀ f, R.len f = 16 → R.hexSides f ≤ 4 ∧
      (0 < R.hexSides f → 0 < R.octSides f → R.hexSides f + R.octSides f ≤ 8)
  atLarge : ∀ f, 18 ≤ R.len f → R.hexSides f ≤ R.len f - 12 ∧
      (0 < R.hexSides f → 0 < R.octSides f → R.hexSides f + R.octSides f ≤ R.len f - 8)

/-- Direct short-face adjacency consequence of Song's Lemma 2(c).
The opposite face of every hexagon/octagon side is long in the stated embedding. -/
def ShortFaceNeighbors : Prop :=
  ∀ f, (R.len f = 6 ∨ R.len f = 8) → ∀ j : ZMod (R.len f),
    12 ≤ R.len (R.opposite ⟨f,j⟩)

def HasAdmissibleLengths : Prop := ∀ f, 6 ≤ R.len f ∧ Even (R.len f)

theorem attachedSides_le_len (f : F) (l : ℕ) : R.attachedSides f l ≤ R.len f := by
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  unfold attachedSides
  exact (Finset.card_filter_le _ _).trans (by simp [ZMod.card])

def sidePay (s : R.Side) : ℚ :=
  if 12 ≤ R.len s.1 then
    (if R.len (R.opposite s) = 6 then 2/3 else 0) +
    (if R.len (R.opposite s) = 8 then 1/4 else 0)
  else 0

theorem face_balance_explicit (hs : R.HasAdmissibleLengths) (hn : R.ShortFaceNeighbors) (f : F) :
    letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
    (R.len f : ℚ) + (∑ j : ZMod (R.len f), R.sidePay (R.other ⟨f,j⟩)) -
      (∑ j : ZMod (R.len f), R.sidePay ⟨f,j⟩) - 10 = R.faceU f := by
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  have hop (j : ZMod (R.len f)) : R.opposite (R.other ⟨f,j⟩) = f := by
    exact congrArg Sigma.fst (R.other_involution ⟨f,j⟩)
  by_cases hl : 12 ≤ R.len f
  · have ha : (∑ j : ZMod (R.len f), R.sidePay (R.other ⟨f,j⟩)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h6 : R.len f ≠ 6 := by omega
      have h8 : R.len f ≠ 8 := by omega
      simp [sidePay,hop,h6,h8]
    have ho (l : ℕ) (v : ℚ) :
       (∑ j : ZMod (R.len f), if R.len (R.opposite ⟨f,j⟩) = l then v else 0) =
       (R.attachedSides f l : ℚ) * v := by
      rw [← Finset.sum_filter]
      simp [attachedSides,nsmul_eq_mul]
    rw [ha]
    simp only [faceU,if_pos hl,sidePay,Finset.sum_add_distrib,ho,charge]
    ring
  · have hcase : R.len f = 6 ∨ R.len f = 8 ∨ R.len f = 10 := by
      obtain ⟨hlow,⟨k,hk⟩⟩ := hs f
      omega
    rcases hcase with h6 | h8 | h10
    · have hin (j : ZMod (R.len f)) : R.sidePay (R.other ⟨f,j⟩) = 2/3 := by
        have hl' := hn f (Or.inl h6) j
        have ht : 12 ≤ R.len (R.other ⟨f,j⟩).1 := hl'
        simp [sidePay,hop,h6,ht]
      simp only [hin]
      simp [faceU,sidePay,h6,Finset.card_univ,ZMod.card]
      norm_num
    · have hin (j : ZMod (R.len f)) : R.sidePay (R.other ⟨f,j⟩) = 1/4 := by
        have hl' := hn f (Or.inr h8) j
        have ht : 12 ≤ R.len (R.other ⟨f,j⟩).1 := hl'
        simp [sidePay,hop,h8,ht]
      simp only [hin]
      simp [faceU,sidePay,h8,Finset.card_univ,ZMod.card]
      norm_num
    · have hin (j : ZMod (R.len f)) : R.sidePay (R.other ⟨f,j⟩) = 0 := by
        simp [sidePay,hop,h10]
      simp only [hin]
      simp [faceU,sidePay,h10]

theorem sum_actual_faceU [Fintype F] (hs : R.HasAdmissibleLengths) (hn : R.ShortFaceNeighbors) :
    (∑ f, R.faceU f) = 2*(Fintype.card E : ℚ)-10*(Fintype.card F : ℚ) := by
  classical
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  let perm : R.Side ≃ R.Side := ⟨R.other,R.other,R.other_involution,R.other_involution⟩
  have hswap : (∑ s : R.Side, R.sidePay (R.other s)) = ∑ s : R.Side, R.sidePay s :=
    Equiv.sum_comp perm R.sidePay
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at hswap
  have hlength : (∑ f, (R.len f : ℚ)) = 2*(Fintype.card E : ℚ) := by
    exact_mod_cast R.sum_face_lengths
  simp only [← R.face_balance_explicit hs hn, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlength,hswap,add_sub_cancel_right]
  simp [Finset.sum_const,mul_comm]

theorem attachedSides_two_le_len (f : F) {x y : ℕ} (hne : x ≠ y) :
    R.attachedSides f x + R.attachedSides f y ≤ R.len f := by
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  unfold attachedSides
  let A := Finset.univ.filter (fun j : ZMod (R.len f) => R.len (R.opposite ⟨f,j⟩) = x)
  let B := Finset.univ.filter (fun j : ZMod (R.len f) => R.len (R.opposite ⟨f,j⟩) = y)
  change A.card + B.card ≤ R.len f
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j ha hb
    exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_univ _).trans (le_of_eq (ZMod.card _))

theorem faceU_of_long {f : F} (h : 12 ≤ R.len f) :
    R.faceU f = charge (R.len f) (R.hexSides f) (R.octSides f) := by
  simp [faceU,h]

theorem faceU_twelve [DecidableEq E] (hs : R.SongFacialBounds) (f : F) (hf : R.len f = 12) :
    R.faceU f = charge 12 0 (R.octSides f) := by
  rw [R.faceU_of_long (by omega), hf, (hs.atTwelve f hf).1]
  rfl

theorem faceU_regular [DecidableEq E] (hs : R.SongFacialBounds) (f : F)
    (hf : R.len f = 12) (ho : R.octSides f = 6) : R.faceU f = 1/2 := by
  rw [R.faceU_twelve hs f hf,ho]
  norm_num [charge]

theorem faceU_fourteen [DecidableEq E] (hs : R.SongFacialBounds) (f : F)
    (hf : R.len f = 14) :
    ((R.hexSides f,R.octSides f) = (2,4) ∧ R.faceU f = 5/3) ∨ 23/12 ≤ R.faceU f := by
  let h := R.hexSides f
  let o := R.octSides f
  have he : R.faceU f = charge 14 h o := by
    rw [R.faceU_of_long (by omega),hf]
    rfl
  have ⟨ho0,hh,hm⟩ := hs.atFourteen f hf
  by_cases hx : (h,o) = (2,4)
  · left
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    change h = 2 at h1
    change o = 4 at h2
    exact ⟨hx,by rw [he,h1,h2]; norm_num [charge]⟩
  · right
    rw [he]
    by_cases h0 : h = 0
    · have ho : (o : ℚ) ≤ 8 := by exact_mod_cast ho0 h0
      rw [h0]
      unfold charge
      norm_num
      linarith
    · by_cases o0 : o = 0
      · have hc : (h : ℚ) ≤ 2 := by exact_mod_cast hh
        rw [o0]
        unfold charge
        norm_num
        linarith
      · exact fourteen_mixed_lower h o hh (hm (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero o0)) hx

theorem faceU_sixteen [DecidableEq E] (hs : R.SongFacialBounds) (f : F) (hf : R.len f = 16) :
    2 ≤ R.faceU f := by
  let h := R.hexSides f
  let o := R.octSides f
  have ⟨hh,hm⟩ := hs.atSixteen f hf
  have he : R.faceU f = charge 16 h o := by rw [R.faceU_of_long (by omega),hf]; rfl
  have hh' : (h : ℚ) ≤ 4 := by exact_mod_cast hh
  rw [he]
  unfold charge
  by_cases h0 : h = 0
  · have hO : o ≤ 16 := (R.attachedSides_le_len f 8).trans (le_of_eq hf)
    have ho' : (o : ℚ) ≤ 16 := by exact_mod_cast hO
    rw [h0]
    norm_num
    linarith
  · by_cases o0 : o = 0
    · rw [o0]
      norm_num
      linarith
    · have hx := hm (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero o0)
      have hi : (h : ℚ)+o ≤ 8 := by exact_mod_cast hx
      linarith

theorem faceU_large [DecidableEq E] (hs : R.SongFacialBounds) (f : F) (hf : 18 ≤ R.len f) :
    (R.len f : ℚ)/3 - 3 ≤ R.faceU f := by
  let h := R.hexSides f
  let o := R.octSides f
  let d := R.len f
  have hd : 18 ≤ d := hf
  have ⟨hh,hm⟩ := hs.atLarge f hf
  have hhN : h + 12 ≤ d := by omega
  have hhQ : (h : ℚ)+12 ≤ d := by exact_mod_cast hhN
  have hdQ : (18 : ℚ) ≤ d := by exact_mod_cast hd
  have he : R.faceU f = charge d h o := R.faceU_of_long (by omega)
  change (d : ℚ)/3-3 ≤ _
  rw [he]
  unfold charge
  by_cases h0 : h = 0
  · have hO : o ≤ d := R.attachedSides_le_len f 8
    have hoQ : (o : ℚ) ≤ d := by exact_mod_cast hO
    rw [h0]
    norm_num
    linarith
  · by_cases o0 : o = 0
    · rw [o0]
      norm_num
      linarith
    · have hM := hm (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero o0)
      have hN : h+o+8 ≤ d := by omega
      have hQ : (h : ℚ)+o+8 ≤ d := by exact_mod_cast hN
      linarith

#print axioms OSP.Thrackle.Ribbon.sum_actual_faceU
end Ribbon
end OSP.Thrackle
