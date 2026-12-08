import RectangleCounts

namespace OSP.Rectangle
open Finset
variable {ι : Type*} [Fintype ι]

noncomputable def atPoint (F : ι → Rect) (p : ℝ × ℝ) : Finset ι := by
  classical exact univ.filter (fun i => (F i).mem p)

@[simp] theorem mem_atPoint (F : ι → Rect) (p : ℝ × ℝ) (i : ι) :
    i ∈ atPoint F p ↔ (F i).mem p := by
  classical simp [atPoint]

def Feasible (F : ι → Rect) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ p, ∑ i ∈ atPoint F p, w i ≤ 1

theorem pointClique (F : ι → Rect) (p : ℝ × ℝ) : Clique F (atPoint F p) :=
  fun i hi j hj => ⟨p,(mem_atPoint ..).1 hi,(mem_atPoint ..).1 hj⟩

theorem feasible_iff (F : ι → Rect) (w : ι → ℝ) :
    Feasible F w ↔ (∀ i, 0 ≤ w i) ∧ ∀ s, Clique F s → ∑ i ∈ s, w i ≤ 1 := by
  classical
  constructor
  · rintro ⟨hw,hf⟩
    refine ⟨hw,fun s hs => ?_⟩
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨p,hp⟩ := helly F s hne hs
    have hsub : s ⊆ atPoint F p := fun i hi => (mem_atPoint ..).2 (hp i hi)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)).trans (hf p)
  · rintro ⟨hw,hc⟩
    exact ⟨hw,fun p => hc _ (pointClique F p)⟩

noncomputable def fractional (F : ι → Rect) : ℝ :=
  sSup {v : ℝ | ∃ w, Feasible F w ∧ ∑ i,w i = v}

theorem fractional_bdd (F : ι → Rect) :
    BddAbove {v : ℝ | ∃ w, Feasible F w ∧ ∑ i,w i = v} := by
  classical
  refine ⟨(Fintype.card ι:ℝ),?_⟩
  rintro v ⟨w,hw,rfl⟩
  calc
    _ ≤ ∑ _ : ι,(1:ℝ) := by
      apply sum_le_sum
      intro i _
      have h := ((feasible_iff F w).1 hw).2 {i} (by simp [Clique,positive_clique])
      simpa using h
    _ = _ := by simp

theorem mass_le_fractional (F : ι → Rect) (w : ι → ℝ) (hw : Feasible F w) :
    (∑ i,w i) ≤ fractional F := le_csSup (fractional_bdd F) ⟨w,hw,rfl⟩

theorem fractional_le (F : ι → Rect) (a : ℝ)
    (h : ∀ w, Feasible F w → ∑ i,w i ≤ a) : fractional F ≤ a := by
  apply csSup_le
  · exact ⟨0,fun _ => 0,⟨fun _ => le_rfl,by simp⟩,by simp⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact h w hw

theorem uniform_fractional [Nonempty ι] (F : ι → Rect) :
    (Fintype.card ι:ℝ)/(omega F:ℝ) ≤ fractional F := by
  have hω : (0:ℝ) < omega F := by exact_mod_cast omega_pos F
  have H := mass_le_fractional F (fun _ => (1:ℝ)/omega F) ((feasible_iff ..).2 ⟨
    fun _ => by positivity,fun s hs => by
      have hc : (s.card:ℝ) ≤ omega F := by exact_mod_cast card_le_familyMax (Clique F) hs
      simp only [sum_const,nsmul_eq_mul,mul_one_div]
      exact (div_le_one hω).2 hc⟩)
  simpa [div_eq_mul_inv] using H

end OSP.Rectangle
