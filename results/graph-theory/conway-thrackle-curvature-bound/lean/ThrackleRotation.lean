import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OSP.Thrackle

def AdjacentRays {n : ℕ} (a b : ZMod n) : Prop :=
  b = a + 1 ∨ a = b + 1

theorem three_pairwise_adjacent_rays {n : ℕ} (hn : 3 ≤ n) (a b c : ZMod n)
    (hab : AdjacentRays a b) (hbc : AdjacentRays b c) (hca : AdjacentRays c a) :
    n = 3 := by
  have hOne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hz : ((1 : ℕ) : ZMod n) = 0 := by push_cast; exact h
    have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hThree : (3 : ZMod n) = 0 := by
    rcases hab with hab | hab <;> rcases hbc with hbc | hbc <;> rcases hca with hca | hca
    · linear_combination -hab-hbc-hca
    · exfalso
      apply hOne
      linear_combination -hab-hbc+hca
    · exfalso
      apply hOne
      linear_combination -hab+hbc-hca
    · exfalso
      apply hOne
      linear_combination hab-hbc-hca
    · exfalso
      apply hOne
      linear_combination hab-hbc-hca
    · exfalso
      apply hOne
      linear_combination -hab+hbc-hca
    · exfalso
      apply hOne
      linear_combination -hab-hbc+hca
    · linear_combination -hab-hbc-hca
  have hz : ((3 : ℕ) : ZMod n) = 0 := by push_cast; exact hThree
  have hd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp hz
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

theorem common_gap_common_octagon_forces_degree_three {n : ℕ} {E : Type*}
    (hn : 3 ≤ n) (ray : ZMod n ↪ E) (gap runA runB : E)
    (s t u : ZMod n)
    (hA : (gap = ray s ∧ runA = ray (s+1)) ∨ (runA = ray s ∧ gap = ray (s+1)))
    (hB : (gap = ray t ∧ runB = ray (t+1)) ∨ (runB = ray t ∧ gap = ray (t+1)))
    (hO : (runA = ray u ∧ runB = ray (u+1)) ∨ (runB = ray u ∧ runA = ray (u+1))) :
    n = 3 := by
  have hpre (x y : E) (j : ZMod n)
      (hh : (x = ray j ∧ y = ray (j+1)) ∨ (y = ray j ∧ x = ray (j+1))) :
      ∃ a b : ZMod n, x = ray a ∧ y = ray b ∧ AdjacentRays a b := by
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨j,j+1,h1,h2,Or.inl rfl⟩
    · exact ⟨j+1,j,h2,h1,Or.inr rfl⟩
  obtain ⟨g,a,hg,ha,hadj⟩ := hpre gap runA s hA
  obtain ⟨g',b,hg',hb,hbdj⟩ := hpre gap runB t hB
  obtain ⟨a',b',ha',hb',hab⟩ := hpre runA runB u hO
  have hgg : g = g' := ray.injective (hg.symm.trans hg')
  have haa : a = a' := ray.injective (ha.symm.trans ha')
  have hbb : b = b' := ray.injective (hb.symm.trans hb')
  subst g'; subst a'; subst b'
  exact three_pairwise_adjacent_rays hn g a b hadj hab (hbdj.symm)

#print axioms common_gap_common_octagon_forces_degree_three
end OSP.Thrackle

namespace OSP.Thrackle

def SectorEnds {n : ℕ} (a b s : ZMod n) : Prop :=
  (a = s ∧ b = s+1) ∨ (b = s ∧ a = s+1)

theorem sectors_sharing_ray {n : ℕ} (g a b s t : ZMod n) (hst : s ≠ t)
    (hA : SectorEnds g a s) (hB : SectorEnds g b t) :
    (a = g+1 ∧ b = g-1) ∨ (a = g-1 ∧ b = g+1) := by
  rcases hA with ⟨hga,ha⟩ | ⟨ha,hga⟩ <;> rcases hB with ⟨hgb,hb⟩ | ⟨hb,hgb⟩
  · exact False.elim (hst (hga.symm.trans hgb))
  · exact Or.inl ⟨by rw [ha,hga],by rw [hb,hgb]; ring⟩
  · exact Or.inr ⟨by rw [ha,hga]; ring,by rw [hb,hgb]⟩
  · exact False.elim (hst (add_right_cancel (hga.symm.trans hgb)))

theorem equal_other_ray_degree_two {n : ℕ} (hn : 2 ≤ n) (g a s t : ZMod n)
    (hst : s ≠ t) (hA : SectorEnds g a s) (hB : SectorEnds g a t) : n = 2 := by
  have hr := sectors_sharing_ray g a a s t hst hA hB
  have hTwo : (2 : ZMod n) = 0 := by
    rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · linear_combination -h1+h2
    · linear_combination h1-h2
  have hz : ((2 : ℕ) : ZMod n) = 0 := by push_cast; exact hTwo
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp hz
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
  omega

theorem third_sector_degree_three (g a b s t : ZMod 3)
    (hst : s ≠ t) (hA : SectorEnds g a s) (hB : SectorEnds g b t) :
    ∃ u : ZMod 3, SectorEnds a b u := by
  have h : (2 : ZMod 3) = -1 := by decide
  refine ⟨g+1,?_⟩
  rcases sectors_sharing_ray g a b s t hst hA hB with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨ha, by rw [hb,show g-1 = g+(-1) by ring,←h]; ring⟩
  · exact Or.inr ⟨hb, by rw [ha,show g-1 = g+(-1) by ring,←h]; ring⟩

#print axioms equal_other_ray_degree_two
#print axioms third_sector_degree_three
end OSP.Thrackle
