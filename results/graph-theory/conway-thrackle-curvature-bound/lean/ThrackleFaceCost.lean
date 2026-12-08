import ThrackleTransitions

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators
variable {V E F : Type*} [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
  [DecidableEq F] {G : PlaneGraph V E} (R : Ribbon G F)

theorem faceA_nonneg (f : F) : 0 ≤ R.faceA f := by
  unfold faceA
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> norm_num

theorem nonregular_actual_face_cost
    (hs : R.SongFacialBounds) (hlens : R.HasAdmissibleLengths) (hsep : R.OctagonsSeparated)
    (f : F) (hl : 12 ≤ R.len f) (hn : ¬(R.len f = 12 ∧ R.octSides f = 6))
    (hshared : R.len f = 12 → ∀ g, R.IsOctagon g → R.sharedSides f g ≤ 2)
    (hno : R.len f ≤ 16 → ∀ j : ZMod (R.len f), R.opposite ⟨f,j⟩ ≠ f)
    (B : Finset (ZMod (R.len f)))
    (hsize : 2*B.card + R.hexSides f + R.octSides f ≤ R.len f)
    (hmark : ∀ j ∈ B, ¬R.IsOctagon (R.opposite ⟨f,j⟩) ∧
      ¬R.IsOctagon (R.opposite ⟨f,j-1⟩))
    (hw : ∀ j ∈ B, R.angleWeight ⟨f,j⟩ ≤ 1/2) :
    R.faceU f + (3/2)*(B.card : ℚ) ≤ 6 * faceSlack (R.faceU f) (R.faceA f) (R.faceQ f) := by
  have ha := R.faceA_nonneg f
  have hb : 0 ≤ (B.card : ℚ) := by positivity
  have hQmax := R.faceQ_with_disjoint_zero_half f hl ∅ ∅ (by simp) (by simp) (by simp)
  simp only [Finset.card_empty,Nat.cast_zero,zero_div,sub_zero] at hQmax
  have hQhalf := R.faceQ_with_disjoint_zero_half f hl ∅ B (by simp) (by simp) hw
  simp only [Finset.card_empty,Nat.cast_zero,sub_zero] at hQhalf
  have hcases : R.len f = 12 ∨ R.len f = 14 ∨ R.len f = 16 ∨ 18 ≤ R.len f := by
    obtain ⟨k,hk⟩ := (hlens f).2
    omega
  have hbAll : (B.card : ℚ) ≤ (R.len f : ℚ)/2 := by
    have hh : 2*B.card ≤ R.len f := by omega
    have hh' : (2:ℚ)*B.card ≤ R.len f := by exact_mod_cast hh
    linarith
  rcases hcases with h12 | h14 | h16 | h18
  · have ho := (hs.atTwelve f h12).2
    have holt : R.octSides f < 6 := by
      by_contra! he
      exact hn ⟨h12,by omega⟩
    have hQ := R.Q_twelve_refined hsep f h12 holt (hshared h12) (hno (by omega)) B hmark hw
    rw [R.faceU_twelve hs f h12]
    exact nonregular_twelve _ holt _ _ _ ha hb hQ
  · rcases R.faceU_fourteen hs f h14 with ⟨he,hu⟩ | hu
    · have hh := congrArg Prod.fst he
      have ho := congrArg Prod.snd he
      change R.hexSides f = 2 at hh
      change R.octSides f = 4 at ho
      have h4 : (B.card : ℚ) ≤ 4 := by
        exact_mod_cast (show B.card ≤ 4 by omega)
      have hQ := R.Q_fourteen_exceptional f h14 hh ho (hno (by omega))
      rw [hu]
      have hu' : charge 14 2 4 = 5/3 := by norm_num [charge]
      simpa only [hu'] using nonregular_fourteen_exceptional _ _ _ ha h4 hQ
    · have h7 : (B.card : ℚ) ≤ 7 := by
        exact_mod_cast (show B.card ≤ 7 by omega)
      have ht : (R.len f : ℚ) = 14 := by exact_mod_cast h14
      exact nonregular_fourteen_generic _ _ _ _ hu ha h7 (hQmax.trans_eq ht)
  · have ht : (R.len f : ℚ) = 16 := by exact_mod_cast h16
    rw [ht] at hQhalf
    exact nonregular_sixteen _ _ _ _ (R.faceU_sixteen hs f h16) ha hb hQhalf
  · have ht : (18 : ℚ) ≤ R.len f := by exact_mod_cast h18
    exact nonregular_large _ _ _ _ _ ht (R.faceU_large hs f h18) ha hbAll hQmax

#print axioms OSP.Thrackle.Ribbon.nonregular_actual_face_cost
end Ribbon
end OSP.Thrackle
