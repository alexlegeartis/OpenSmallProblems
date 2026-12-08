import RectangleFractional
namespace OSP.Rectangle
open Finset

noncomputable def actualPatterns {ι : Type} [Fintype ι] (F : ι → Rect) : Finset (Finset ι) := by
  classical
  exact (univ : Finset ι).powerset.filter (fun S => ∃ p, atPoint F p = S)

theorem actualPatterns_iff {ι : Type} [Fintype ι] (F : ι → Rect) (S : Finset ι) :
    S ∈ actualPatterns F ↔ ∃ p, atPoint F p = S := by
  classical simp [actualPatterns]

def PackingFor {ι : Type} [Fintype ι] (A : Finset (Finset ι)) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ S ∈ A, ∑ i ∈ S,w i ≤ 1

noncomputable def CoverFor {ι : Type} (A : Finset (Finset ι)) (v : Finset ι → ℝ) : Prop := by
  classical
  exact (∀ S ∈ A, 0 ≤ v S) ∧ ∀ i : ι, 1 ≤ ∑ S ∈ A.filter (i ∈ ·), v S

/-- Standard finite LP strong duality with attainment, specialized to 0–1 incidence,
unit objective and every variable appearing in some row. -/
def FiniteIncidenceLPDuality : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : Finset (Finset ι)),
    (∀ i : ι, ∃ S ∈ A, i ∈ S) →
    ∃ (w : ι → ℝ) (v : Finset ι → ℝ), PackingFor A w ∧ CoverFor A v ∧
      ((∑ i,w i) = ∑ S ∈ A,v S) ∧
      (∀ w', PackingFor A w' → (∑ i,w' i) ≤ ∑ i,w i) ∧
      (∀ v', CoverFor A v' → (∑ S ∈ A,v S) ≤ ∑ S ∈ A,v' S)

theorem packing_actualPatterns {ι : Type} [Fintype ι] (F : ι → Rect) (w : ι → ℝ) :
    PackingFor (actualPatterns F) w ↔ Feasible F w := by
  constructor
  · rintro ⟨h,wc⟩
    exact ⟨h,fun p => wc _ ((actualPatterns_iff ..).2 ⟨p,rfl⟩)⟩
  · rintro ⟨h,wc⟩
    refine ⟨h,fun S hS => ?_⟩
    obtain ⟨p,rfl⟩ := (actualPatterns_iff ..).1 hS
    exact wc p

noncomputable def fractionalPiercing {ι : Type} [Fintype ι] (F : ι → Rect) : ℝ :=
  sInf {x : ℝ | ∃ v, CoverFor (actualPatterns F) v ∧ ∑ S ∈ actualPatterns F,v S = x}

theorem actual_fractional_packing_piercing_dual (hLP : FiniteIncidenceLPDuality)
    {ι : Type} [Fintype ι] (F : ι → Rect) : fractional F = fractionalPiercing F := by
  classical
  have hcover : ∀ i : ι, ∃ S ∈ actualPatterns F, i ∈ S := by
    intro i
    let p := ((F i).left,(F i).bottom)
    exact ⟨atPoint F p,(actualPatterns_iff ..).2 ⟨p,rfl⟩,(mem_atPoint ..).2
      ⟨le_rfl,(F i).horiz,le_rfl,(F i).vert⟩⟩
  obtain ⟨w,v,hw,hv,he,hw',hopt⟩ := hLP (actualPatterns F) hcover
  have hp : fractional F = ∑ i,w i := le_antisymm
    (fractional_le F _ (fun w' hwF => hw' w' ((packing_actualPatterns ..).2 hwF)))
    (mass_le_fractional F _ ((packing_actualPatterns ..).1 hw))
  have hd : fractionalPiercing F = ∑ S ∈ actualPatterns F,v S := by
    have hmin : ∀ x ∈ {x : ℝ | ∃ v, CoverFor (actualPatterns F) v ∧
        ∑ S ∈ actualPatterns F,v S = x}, (∑ S ∈ actualPatterns F,v S) ≤ x := by
      rintro _ ⟨v',hv',rfl⟩
      exact hopt v' hv'
    exact le_antisymm (csInf_le ⟨_,hmin⟩ ⟨v,hv,rfl⟩)
      (le_csInf ⟨_,v,hv,rfl⟩ hmin)
  exact hp.trans (he.trans hd.symm)

#print axioms actual_fractional_packing_piercing_dual
end OSP.Rectangle
