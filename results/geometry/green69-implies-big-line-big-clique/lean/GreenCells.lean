import GreenTransfer
namespace OSP.Green69
open Finset
open scoped BigOperators
noncomputable section

/-- Adequate finite data from a uniform cubic decomposition. This is the
remaining geometry obligation, not a theorem assumed without proof. -/
def CubicCells : Prop :=
  ∀ k ≥ 2, ∃ (R D : ℕ), 0<R ∧
  ∀ (A T : Finset Plane) (F : MvPolynomial (Fin 2) ℝ),
    ¬HasLine A k → F≠0 → F.totalDegree≤3 → T⊆A → (∀ p∈T, onCubic F p) →
    ∃ (discard : Finset Plane) (part : Fin R→Finset Plane),
      discard.card≤D ∧
      T⊆discard ∪ univ.biUnion part ∧ ∀ j, ArcChart A ((part j).card)

theorem chart_cover_of_cells (hCell : CubicCells) : CubicChartCover := by
  classical
  intro k hk
  obtain ⟨R,D,hR,hcover⟩ := hCell k hk
  have hRR : (0:ℝ)<R := by exact_mod_cast hR
  refine ⟨1/(2*(R:ℝ)),by positivity,2*D+1,?_⟩
  intro A T F hLine hF hdeg hsub hLoc ht
  obtain ⟨discard,part,hd,hC,hArc⟩ := hcover A T F hLine hF hdeg hsub hLoc
  have hbound : T.card ≤ discard.card + ∑ j : Fin R, (part j).card :=
    (card_le_card hC).trans (card_union_le _ _ |>.trans
      (Nat.add_le_add_left (card_biUnion_le) _))
  have hTR : (2*(discard.card:ℝ)) ≤ (T.card:ℝ) := by
    exact_mod_cast (show 2*discard.card≤T.card by omega)
  have hc : ∃ j : Fin R, (T.card:ℝ)/(2*(R:ℝ)) ≤ ((part j).card:ℝ) := by
    by_contra! h
    have hne : (univ : Finset (Fin R)).Nonempty :=
      ⟨⟨0,hR⟩,mem_univ _⟩
    have hlt : ∑ j : Fin R, ((part j).card:ℝ) <
        ∑ _j : Fin R, (T.card:ℝ)/(2*(R:ℝ)) :=
      sum_lt_sum_of_nonempty hne (fun j _ => h j)
    have hEq : (∑ _j : Fin R, (T.card:ℝ)/(2*(R:ℝ))) = (T.card:ℝ)/2 := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [hEq] at hlt
    have H : (T.card:ℝ)≤(discard.card:ℝ)+∑ j : Fin R, ((part j).card:ℝ) := by
      exact_mod_cast hbound
    linarith
  obtain ⟨j,hj⟩ := hc
  exact ⟨_,by simpa only [one_div,mul_comm ((2:ℝ)*(R:ℝ))⁻¹,← div_eq_mul_inv] using hj,hArc j⟩

theorem green69_to_bigline_from_cells (hT : TuranNonedges) (hCell : CubicCells)
    (h69 : Green69) : BigLineBigClique :=
  green69_to_bigline_given_cubic_chart hT (chart_cover_of_cells hCell) h69

#print axioms chart_cover_of_cells
#print axioms green69_to_bigline_from_cells
end
end OSP.Green69
