import ThrackleExceptional
import ThrackleWeights

namespace OSP.Thrackle
namespace Ribbon
namespace ChartSystem
open scoped BigOperators
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F} (P : R.ChartSystem T)

theorem gap_side_external (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (i : Fin 2) : R.opposite (P.gap s i) ≠ P.1 s.1 := by
  intro hh
  cases qeq : R.other (P.gap s i) with
  | mk f k =>
    unfold Ribbon.opposite at hh
    rw [qeq] at hh
    change f = P.1 s.1 at hh
    subst f
    have he := R.OtherSide_spec (P.gap s i)
    rw [qeq] at he
    exact R.other_fixed_free _ (qeq.trans (congrArg (Sigma.mk (P.1 s.1)) (hE s.1 he)))

theorem end_degree_ne_two (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (i : Fin 2) : G.degree (P.endVertex s i) ≠ 2 := by
  intro he
  have hex : R.opposite (P.endRun s i) ≠ (P.endSector s i).1 := by
    rw [P.endRun_opposite,P.endSector_face]
    exact P.endLabel_ne_face _ _
  have hg : R.opposite (P.gap s i) ≠ (P.endSector s i).1 := by
    rw [P.endSector_face]
    exact P.gap_side_external hE s i
  have hOct : R.IsOctagon (R.opposite (P.endRun s i)) := by
    rw [P.endRun_opposite]
    exact P.end_on_label_oct _ _
  fin_cases i
  · change G.degree (P.gapStart s) = 2 at he
    have hprev : R.prevSide (P.gap s 0) = P.run s 1 := P.prev_gap_run s
    have h := R.degree_two_other_sides_same_face (P.gap s 0) he
      ⟨by rw [hprev]; exact hex, hg⟩
    rw [hprev] at h
    exact (P.2 s.1).gap_no_oct s.2 0 (h ▸ hOct)
  · change G.degree (P.gapEnd s) = 2 at he
    have hn := P.next_gap_run s
    have h := R.degree_two_other_sides_same_face (R.nextSide (P.gap s 1)) he
      ⟨by rw [R.prev_nextSide]; exact hg,by rw [hn]; exact hex⟩
    rw [R.prev_nextSide,hn] at h
    exact (P.2 s.1).gap_no_oct s.2 1 (h.symm ▸ hOct)

theorem gap_no_hex (hS : R.SongFacialBounds) (s : Dart T) (i : Fin 2) :
    ¬R.IsHexagon (R.opposite (P.gap s i)) := by
  intro h
  have hz := (hS.atTwelve (P.1 s.1) (P.2 s.1).length).1
  haveI : NeZero (R.len (P.1 s.1)) := ⟨(R.positive _).ne'⟩
  have ht : 0 < R.hexSides (P.1 s.1) :=
    Finset.card_pos.mpr ⟨(P.gap s i).2, by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  omega

theorem short_gap_is_decagon (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (s : Dart T) (h : R.len (P.gapOpposite s) < 12) : R.IsDecagon (P.gapOpposite s) := by
  have h6 : R.len (P.gapOpposite s) ≠ 6 := P.gap_no_hex hS s 0
  have h8 : R.len (P.gapOpposite s) ≠ 8 := P.no_gap_opposite_octagon s
  obtain ⟨hl,⟨k,hk⟩⟩ := hL (P.gapOpposite s)
  unfold Ribbon.IsDecagon
  omega

def Mode1 (s : Dart T) : Prop := P.mate s = s ∧ G.degree (P.gapMiddle s) ≠ 2
def Mode2 (s : Dart T) : Prop := P.mate s = s ∧ P.Exceptional s
def Mode3 (s : Dart T) : Prop := P.mate s = s ∧ G.degree (P.gapMiddle s) = 2 ∧
  12 ≤ R.len (P.gapOpposite s) ∧ ∃ i, 4 ≤ G.degree (P.endVertex s i)
def Mode4 (s : Dart T) : Prop := P.mate s = s ∧ G.degree (P.gapMiddle s) = 2 ∧
  12 ≤ R.len (P.gapOpposite s) ∧ G.degree (P.gapStart s) = 3 ∧ G.degree (P.gapEnd s) = 3

theorem mode_exhaustive (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hmin : ∀ v, 2 ≤ G.degree v) (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) :
    P.mate s = s ↔ P.Mode1 s ∨ P.Mode2 s ∨ P.Mode3 s ∨ P.Mode4 s := by
  classical
  constructor
  · intro hb
    by_cases hm : G.degree (P.gapMiddle s) = 2
    · by_cases hl : 12 ≤ R.len (P.gapOpposite s)
      · by_cases hx : ∃ i, 4 ≤ G.degree (P.endVertex s i)
        · exact Or.inr (Or.inr (Or.inl ⟨hb,hm,hl,hx⟩))
        · have hp (i : Fin 2) : G.degree (P.endVertex s i) = 3 := by
            have h1 := P.end_degree_ne_two hE s i
            have h2 := hmin (P.endVertex s i)
            have h3 : ¬4 ≤ G.degree (P.endVertex s i) := fun h => hx ⟨i,h⟩
            omega
          exact Or.inr (Or.inr (Or.inr ⟨hb,hm,hl,hp 0,hp 1⟩))
      · exact Or.inr (Or.inl ⟨hb,hm,P.short_gap_is_decagon hS hL s (Nat.lt_of_not_ge hl)⟩)
    · exact Or.inl ⟨hb,hm⟩
  · rintro (h | h | h | h) <;> exact h.1

local instance (s : Dart T) : Decidable (P.Exceptional s) :=
  inferInstanceAs (Decidable (G.degree (P.gapMiddle s) = 2 ∧ R.len (P.gapOpposite s) = 10))

theorem angle_at_gap [Fintype F]
    (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hE : ∀ t, Function.Injective (R.edge (P.1 t))) (s : Dart T) :
    R.angleWeight (P.gap s 1) =
    if G.degree (P.gapMiddle s) = 2 then if P.Exceptional s then 1 else 1/2 else 0 := by
  classical
  by_cases hd : G.degree (P.gapMiddle s) = 2
  · let c := P.receiver s
    have he : (P.gap s 1) ≠ c := fun h => P.gap_opposite_sector_ne_source hE s
      ((P.receiver_face s).symm.trans (congrArg Sigma.fst h).symm)
    have hv : R.vertex (P.gap s 1).1 (P.gap s 1).2 = R.vertex c.1 c.2 := (P.receiver_vertex s).symm
    have hLong : 12 ≤ R.len (P.gap s 1).1 := (P.2 s.1).length.ge
    rw [if_pos hd]
    by_cases hx : P.Exceptional s
    · rw [if_pos hx]
      apply R.angleWeight_other_short _ c hv hd hLong
      change R.len (P.receiver s).1 < 12
      rw [P.receiver_face]
      have hh : R.len (P.gapOpposite s) = 10 := hx.2
      omega
    · rw [if_neg hx]
      apply R.angleWeight_two_long _ c he hv hd hLong
      change 12 ≤ R.len (P.receiver s).1
      rw [P.receiver_face]
      exact Nat.le_of_not_gt (fun h => hx ⟨hd,P.short_gap_is_decagon hS hL s h⟩)
  · rw [if_neg hd]
    exact R.angleWeight_zero _ hd

#print axioms angle_at_gap
#print axioms mode_exhaustive
end ChartSystem
end Ribbon
end OSP.Thrackle
