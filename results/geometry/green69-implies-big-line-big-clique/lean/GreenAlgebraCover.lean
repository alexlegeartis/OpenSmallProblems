import GreenGraphChart
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent

namespace OSP.Green69
open Finset
noncomputable section
abbrev PlanePolynomial := MvPolynomial (Fin 2) ℝ
local instance (F : PlanePolynomial) : DecidablePred (onCubic F) := fun _ => Classical.propDecidable _

/-- Elementary coefficient description of a degree-one real plane polynomial. -/
def LinearAffineLocus : Prop :=
  ∀ F : PlanePolynomial, F.totalDegree=1 →
    ∃ a b c : ℝ, (a≠0 ∨ b≠0) ∧ ∀ p : Plane, onCubic F p → a*p.1+b*p.2=c

/-- Uniform graph-arc decomposition on the zero set of an irreducible conic
(Leroux Proposition 5.3.6 plus the singleton/empty singular irreducible case)
or cubic (Sarkar Lemma 4.2, graph and curvature portions). This does not
mention visibility, point density, or a conjecture. -/
def IrreducibleGraphArcs (d : ℕ) : Prop :=
  ∀ (F : PlanePolynomial), Irreducible F → F.totalDegree=d →
    ∀ A : Finset Plane, ∃ (E : Finset Plane) (pieces : List (Finset Plane)),
      E.card≤36 ∧ pieces.length≤54 ∧
      (∀ P∈pieces,P⊆A ∧ GraphPatch P) ∧
      ∀ p∈A, onCubic F p → p∈E ∨ ∃ P∈pieces,p∈P

theorem affine_line_collinear {a b c : ℝ} (h : a≠0 ∨ b≠0)
    {p q z : Plane} (hp : a*p.1+b*p.2=c) (hq : a*q.1+b*q.2=c)
    (hz : a*z.1+b*z.2=c) : Collinear3 p q z := by
  unfold Collinear3
  rcases h with ha|hb
  · apply mul_left_cancel₀ ha
    linear_combination (z.2-p.2)*(hq-hp)-(q.2-p.2)*(hz-hp)
  · apply mul_left_cancel₀ hb
    linear_combination (q.1-p.1)*(hz-hp)-(z.1-p.1)*(hq-hp)

theorem line_finite_bound (A : Finset Plane) {k : ℕ} (hk : 2≤k)
    (hA : ¬ HasLine A k) {F : PlanePolynomial} (hF : F.totalDegree=1)
    (hL : LinearAffineLocus) :
    (A.filter (onCubic F)).card ≤ k-1 := by
  classical
  obtain ⟨a,b,c,hab,hc⟩ := hL F hF
  let E := A.filter (onCubic F)
  change E.card≤k-1
  by_contra! h
  have hn : 1<E.card := by omega
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hn
  apply hA
  refine ⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,hne,E,filter_subset _ _,by omega,?_⟩
  intro z hz
  exact affine_line_collinear hab (hc p (mem_filter.mp hp).2)
    (hc q (mem_filter.mp hq).2) (hc z (mem_filter.mp hz).2)

def DegreeCover (A : Finset Plane) (F : PlanePolynomial) (k : ℕ) : Prop :=
  ∃ (E : Finset Plane) (pieces : List (Finset Plane)),
    E.card≤(36+k)*F.totalDegree ∧ pieces.length≤54*F.totalDegree ∧
    (∀ P∈pieces,P⊆A ∧ GraphPatch P) ∧
    ∀ p∈A, onCubic F p → p∈E ∨ ∃ P∈pieces,p∈P

theorem unit_has_no_zeros {F : PlanePolynomial} (hU : IsUnit F) (p : Plane) :
    ¬ onCubic F p := by
  unfold onCubic
  exact (hU.map (MvPolynomial.eval _)).ne_zero

theorem cover_mul {A : Finset Plane} {F G : PlanePolynomial} {k : ℕ}
    (hFn : F≠0) (hGn : G≠0)
    (hF : DegreeCover A F k) (hG : DegreeCover A G k) : DegreeCover A (F*G) k := by
  classical
  obtain ⟨E,L,hE,hL,hgood,hcov⟩ := hF
  obtain ⟨E',L',hE',hL',hgood',hcov'⟩ := hG
  refine ⟨E∪E',L++L',?_,?_,?_,?_⟩
  · rw [MvPolynomial.totalDegree_mul_of_isDomain hFn hGn,mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add hE hE')
  · rw [List.length_append,MvPolynomial.totalDegree_mul_of_isDomain hFn hGn,mul_add]
    exact Nat.add_le_add hL hL'
  · intro P hP
    rcases List.mem_append.mp hP with h|h
    · exact hgood P h
    · exact hgood' P h
  · intro p hp hzero
    unfold onCubic at hzero
    rw [map_mul] at hzero
    rcases mul_eq_zero.mp hzero with h|h
    · rcases hcov p hp h with hh|⟨P,hP,hp'⟩
      · exact Or.inl (mem_union_left _ hh)
      · exact Or.inr ⟨P,List.mem_append_left _ hP,hp'⟩
    · rcases hcov' p hp h with hh|⟨P,hP,hp'⟩
      · exact Or.inl (mem_union_right _ hh)
      · exact Or.inr ⟨P,List.mem_append_right _ hP,hp'⟩

theorem unit_of_degree_zero {F : PlanePolynomial} (hF : F≠0)
    (hdeg : F.totalDegree=0) : IsUnit F := by
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hn : F.coeff 0≠0 := by
    intro hz
    exact hF (by simpa [hz] using he)
  exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hn,hdeg⟩

theorem degree_cover_bound (hL : LinearAffineLocus)
    (h2 : IrreducibleGraphArcs 2) (h3 : IrreducibleGraphArcs 3)
    {k : ℕ} (hk : 2≤k) (A : Finset Plane) (hA : ¬ HasLine A k) :
    ∀ F : PlanePolynomial, F≠0 → F.totalDegree≤3 → DegreeCover A F k := by
  classical
  intro F
  refine Nat.strong_induction_on F.totalDegree
    (p:=fun n => ∀ G : PlanePolynomial, G.totalDegree=n →
      G≠0 → G.totalDegree≤3 → DegreeCover A G k) ?_ F rfl
  intro n ih G hGn hG hdeg
  by_cases hU : IsUnit G
  · exact ⟨∅,[],by simp,by simp,by simp,fun p _ h => (unit_has_no_zeros hU p h).elim⟩
  have hpos : 0<G.totalDegree := by
    by_contra! h
    exact hU (unit_of_degree_zero hG (Nat.eq_zero_of_le_zero h))
  by_cases hI : Irreducible G
  · have H : G.totalDegree=1 ∨ G.totalDegree=2 ∨ G.totalDegree=3 := by omega
    rcases H with h|h|h
    · let E := A.filter (onCubic G)
      have hd : E.card≤k-1 := line_finite_bound A hk hA h hL
      exact ⟨E,[],by rw [h]; omega,by simp,by simp,
        fun p hp hh => Or.inl (mem_filter.mpr ⟨hp,hh⟩)⟩
    · obtain ⟨E,P,hE,hP,hg,hc⟩ := h2 G hI h A
      exact ⟨E,P,by rw [h]; omega,by rw [h]; omega,hg,hc⟩
    · obtain ⟨E,P,hE,hP,hg,hc⟩ := h3 G hI h A
      exact ⟨E,P,by rw [h]; omega,by rw [h]; omega,hg,hc⟩
  · have hfac : ∃ U V : PlanePolynomial, G=U*V ∧ ¬ IsUnit U ∧ ¬ IsUnit V := by
      by_contra! hn
      exact hI (irreducible_iff.mpr ⟨hU,fun {a b} h => by
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · exact Or.inr (hn a b h ha)⟩)
    obtain ⟨U,V,hUV,hUn,hVn⟩ := hfac
    have hU0 : U≠0 := by intro h; exact hG (by simp [hUV,h])
    have hV0 : V≠0 := by intro h; exact hG (by simp [hUV,h])
    have hUD : 0<U.totalDegree := by
      by_contra! h
      exact hUn (unit_of_degree_zero hU0 (by omega))
    have hVD : 0<V.totalDegree := by
      by_contra! h
      exact hVn (unit_of_degree_zero hV0 (by omega))
    have hT : n=U.totalDegree+V.totalDegree := by
      rw [← hGn,hUV,MvPolynomial.totalDegree_mul_of_isDomain hU0 hV0]
    rw [hUV]
    exact cover_mul hU0 hV0 (ih _ (by omega) U rfl hU0 (by omega))
      (ih _ (by omega) V rfl hV0 (by omega))

theorem cubic_cells_from_published_arcs (hLin : LinearAffineLocus)
    (h2 : IrreducibleGraphArcs 2) (h3 : IrreducibleGraphArcs 3) : CubicCells := by
  classical
  intro k hk
  refine ⟨162,(36+k)*3,by decide,?_⟩
  intro A T F hLine hF hdeg hsub hLoc
  obtain ⟨E,P,hE,hP,hgood,hcov⟩ := degree_cover_bound hLin h2 h3 hk A hLine F hF hdeg
  have hlen : P.length≤162 := hP.trans (Nat.mul_le_mul_left _ hdeg)
  let parts (i : Fin 162) : Finset Plane :=
    if hi : i.val<P.length then P[i.val]'hi else ∅
  refine ⟨E,parts,hE.trans (Nat.mul_le_mul_left _ hdeg),?_,?_⟩
  · intro p hp
    rcases hcov p (hsub hp) (hLoc p hp) with he|⟨Q,hQ,hp'⟩
    · exact mem_union_left _ he
    · obtain ⟨i,hi,he⟩ := List.getElem_of_mem hQ
      have hir : i<162 := hi.trans_le hlen
      apply mem_union_right
      exact mem_biUnion.mpr ⟨⟨i,hir⟩,mem_univ _,by simpa [parts,hi,he] using hp'⟩
  · intro i
    by_cases hi : i.val<P.length
    · have h := hgood _ (List.getElem_mem (l:=P) hi)
      simpa [parts,hi] using graph_patch_chart A _ h.1 h.2
    · simpa [parts,hi] using arc_chart_zero A

theorem green69_to_bigline (hT : TuranNonedges) (hLin : LinearAffineLocus)
    (h2 : IrreducibleGraphArcs 2) (h3 : IrreducibleGraphArcs 3) (h69 : Green69) :
    BigLineBigClique :=
  green69_to_bigline_from_cells hT (cubic_cells_from_published_arcs hLin h2 h3) h69

#print axioms degree_cover_bound
#print axioms cubic_cells_from_published_arcs
#print axioms green69_to_bigline
end
end OSP.Green69
