import BorsukSevenThinWeightBox
namespace OSP.Borsuk.ThinCertificate

structure QPBox where
  ql : ℚ
  qh : ℚ
  pl : ℚ
  ph : ℚ

def QPBox.contains (b : QPBox) (q p : ℝ) : Prop :=
  (b.ql:ℝ)≤q ∧ q≤(b.qh:ℝ) ∧ (b.pl:ℝ)≤p ∧ p≤(b.ph:ℝ)

inductive QPProof (α : Type)
  | leaf (certificate : α)
  | cutQ (atQ : ℚ) (left right : QPProof α)
  | cutP (atP : ℚ) (left right : QPProof α)
deriving Inhabited

def QPProof.check {α : Type} (ok : QPBox → α → Bool) (box : QPBox) :
    QPProof α → Bool
  | .leaf a => ok box a
  | .cutQ q left right => check ok { box with qh:=q } left &&
      check ok { box with ql:=q } right
  | .cutP p left right => check ok { box with ph:=p } left &&
      check ok { box with pl:=p } right

theorem QPProof.sound {α : Type} {ok : QPBox → α → Bool} {Goal : ℝ → ℝ → Prop}
    (leaf : ∀ {b a}, ok b a=true → ∀ {q p}, b.contains q p → Goal q p)
    {tree : QPProof α} {b : QPBox} (h : tree.check ok b=true)
    {q p : ℝ} (hq : b.contains q p) : Goal q p := by
  induction tree generalizing b with
  | leaf a => exact leaf h hq
  | cutQ v left right hl hr =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hv : q≤(v:ℝ)
    · exact hl h.1 ⟨hq.1,hv,hq.2.2.1,hq.2.2.2⟩
    · exact hr h.2 ⟨(lt_of_not_ge hv).le,hq.2.1,hq.2.2.1,hq.2.2.2⟩
  | cutP v left right hl hr =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hv : p≤(v:ℝ)
    · exact hl h.1 ⟨hq.1,hq.2.1,hq.2.2.1,hv⟩
    · exact hr h.2 ⟨hq.1,hq.2.1,(lt_of_not_ge hv).le,hq.2.2.2⟩

#print axioms QPProof.sound
end OSP.Borsuk.ThinCertificate
