import BrannenAttain
open MeasureTheory
open scoped ENNReal

namespace OSP.Brannen

def diagonalZonotope (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ t : ℝ, |t| ≤ 1 ∧ ∀ i, |x i-t| ≤ 1}

def spreadCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, |x i| ≤ 2) ∧ ∀ i j, x i - x j ≤ 2}

theorem diagonalZonotope_eq (n : ℕ) : diagonalZonotope (n+1) = spreadCube (n+1) := by
  ext x
  constructor
  · rintro ⟨t,ht,hx⟩
    refine ⟨fun i => abs_le.mpr ⟨?_,?_⟩, fun i j => ?_⟩
    · linarith [(abs_le.mp ht).1,(abs_le.mp (hx i)).1]
    · linarith [(abs_le.mp ht).2,(abs_le.mp (hx i)).2]
    · linarith [(abs_le.mp (hx i)).2,(abs_le.mp (hx j)).1]
  · rintro ⟨hx,h⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    refine ⟨max (-1) (x i-1),abs_le.mpr ⟨le_max_left _ _,?_⟩,fun j => abs_le.mpr ⟨?_,?_⟩⟩
    · have he := (abs_le.mp (hx i)).2
      exact max_le (by norm_num) (by linarith)
    · have ha := (abs_le.mp (hx j)).1
      by_cases hh : -1≤x i-1
      · rw [max_eq_right hh]
        linarith [h i j]
      · rw [max_eq_left (le_of_not_ge hh)]
        linarith
    · have hj := hi j (Finset.mem_univ j)
      have hh := le_max_right (-1:ℝ) (x i-1)
      linarith

def maxPiece {n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
  {x | x i ∈ Set.Ioc (0:ℝ) 2 ∧
       ∀ j, x i-2 ≤ x j ∧ x j ≤ x i ∧ (j < i → x j < x i)}

def nonpositiveCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => -2) (fun _ => 0)

theorem spreadCube_decompose (n : ℕ) :
    spreadCube (n+1) = nonpositiveCube (n+1) ∪ ⋃ i : Fin (n+1), maxPiece i := by
  classical
  ext x
  constructor
  · rintro ⟨hx,hs⟩
    by_cases ha : ∀ i, x i≤0
    · exact Or.inl ⟨fun i => (abs_le.mp (hx i)).1,ha⟩
    · push Not at ha
      obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      let M := Finset.univ.filter (fun j => x j = x i)
      have hM : M.Nonempty := ⟨i,by simp [M]⟩
      let j := M.min' hM
      have hje : x j = x i := (Finset.mem_filter.mp (Finset.min'_mem M hM)).2
      refine Or.inr (Set.mem_iUnion.mpr ⟨j,⟨⟨?_,(abs_le.mp (hx j)).2⟩,?_⟩⟩)
      · obtain ⟨k,hk⟩ := ha
        exact hk.trans_le (hje ▸ hm k (Finset.mem_univ k))
      · intro k
        have hle : x k ≤ x j := hje ▸ hm k (Finset.mem_univ k)
        refine ⟨by linarith [hs j k],hle,fun hlt => lt_of_le_of_ne hle ?_⟩
        intro eq
        have hkm : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k,eq.trans hje⟩
        exact (not_le_of_gt hlt) (Finset.min'_le M k hkm)
  · rintro (hx|hx)
    · exact ⟨fun i => abs_le.mpr ⟨hx.1 i,by linarith [hx.2 i]⟩,
        fun i j => by linarith [hx.2 i,hx.1 j]⟩
    · obtain ⟨i,hi,hh⟩ := Set.mem_iUnion.mp hx
      exact ⟨fun j => abs_le.mpr ⟨by linarith [hi.1,(hh j).1],(hh j).2.1.trans hi.2⟩,
        fun j k => by linarith [(hh j).2.1,(hh k).1]⟩

theorem maxPiece_disjoint {n : ℕ} {i j : Fin (n+1)} (hne : i≠j) :
    Disjoint (maxPiece i) (maxPiece j) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨_,hi⟩ ⟨_,hj⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ((hj i).2.2 h).not_ge ((hi j).2.1)
  · exact ((hi j).2.2 h).not_ge ((hj i).2.1)

theorem maxPiece_measurable {n : ℕ} (i : Fin (n+1)) : MeasurableSet (maxPiece i) := by
  classical
  simp only [maxPiece,Set.ofPred_and,Set.ofPred_forall]
  refine (measurableSet_Ioc.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun j => (measurableSet_le ((measurable_pi_apply i).sub measurable_const)
      (measurable_pi_apply j)).inter ((measurableSet_le (measurable_pi_apply j)
      (measurable_pi_apply i)).inter ?_))
  by_cases h : j < i
  · have hh : MeasurableSet {x : Fin (n+1) → ℝ | x j < x i} :=
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    simpa [h] using hh
  · simp [h]

theorem volume_maxPiece {n : ℕ} (i : Fin (n+1)) :
    volume (maxPiece i) = (2:ℝ≥0∞)^(n+1) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ i
  let B (t : ℝ) (j : Fin n) :=
    if i.succAbove j < i then Set.Ico (t-2) t else Set.Icc (t-2) t
  let T : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Ioc (0:ℝ) 2 ∧ p.2 ∈ Set.pi Set.univ (B p.1)}
  have hpre : e ⁻¹' T = maxPiece i := by
    ext x
    change (x i ∈ Set.Ioc (0:ℝ) 2 ∧
      (fun j : Fin n => x (i.succAbove j)) ∈ Set.pi Set.univ (B (x i))) ↔ _
    constructor
    · rintro ⟨h0,hx⟩
      refine ⟨h0, i.forall_iff_succAbove.mpr ⟨?_,fun j => ?_⟩⟩
      · exact ⟨by linarith,le_rfl,fun h => (lt_irrefl _ h).elim⟩
      · have he := hx j (Set.mem_univ j)
        by_cases hh : i.succAbove j < i
        · simp only [B,if_pos hh] at he
          exact ⟨he.1,he.2.le,fun _ => he.2⟩
        · simp only [B,if_neg hh] at he
          exact ⟨he.1,he.2,fun h => (hh h).elim⟩
    · rintro ⟨h0,hx⟩
      refine ⟨h0,fun j _ => ?_⟩
      by_cases hh : i.succAbove j < i
      · simp only [B,if_pos hh]
        exact ⟨(hx _).1,(hx _).2.2 hh⟩
      · simp only [B,if_neg hh]
        exact ⟨(hx _).1,(hx _).2.1⟩
  have hT : MeasurableSet T := e.measurableSet_preimage.mp (hpre ▸ maxPiece_measurable i)
  rw [←hpre,←Measure.map_apply hm.measurable hT,hm.map_eq,Measure.volume_eq_prod,
    Measure.prod_apply hT]
  have hF (t : ℝ) : volume (Prod.mk t ⁻¹' T) =
        (Set.Ioc (0:ℝ) 2).indicator (fun _ => (2:ℝ≥0∞)^n) t := by
    by_cases ht : t ∈ Set.Ioc (0:ℝ) 2
    · have he : Prod.mk t ⁻¹' T = Set.pi Set.univ (B t) := by
        ext z
        change (t ∈ Set.Ioc (0:ℝ) 2 ∧ z ∈ Set.pi Set.univ (B t)) ↔ _
        exact and_iff_right ht
      rw [he,Set.indicator_of_mem ht,MeasureTheory.volume_pi_pi]
      have hB (j : Fin n) : volume (B t j) = 2 := by
        by_cases hh : i.succAbove j < i
        · rw [show B t j = Set.Ico (t-2) t by simp [B,hh],Real.volume_Ico]
          rw [show t-(t-2)=2 by ring]
          norm_num
        · rw [show B t j = Set.Icc (t-2) t by simp [B,hh],Real.volume_Icc]
          rw [show t-(t-2)=2 by ring]
          norm_num
      simp [hB]
    · have he : Prod.mk t ⁻¹' T = ∅ := by
        ext z
        change (t ∈ Set.Ioc (0:ℝ) 2 ∧ z ∈ Set.pi Set.univ (B t)) ↔ False
        exact ⟨fun h => ht h.1,False.elim⟩
      rw [he,measure_empty,Set.indicator_of_notMem ht]
  simp_rw [hF]
  rw [lintegral_indicator measurableSet_Ioc,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ioc]
  norm_num [pow_succ]

theorem volume_diagonalZonotope (n : ℕ) :
    volume (diagonalZonotope (n+1)) = ((n:ℝ≥0∞)+2)*2^(n+1) := by
  have hd : Disjoint (nonpositiveCube (n+1)) (⋃ i : Fin (n+1), maxPiece i) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    exact (not_le_of_gt hi.1.1) (hx.2 i)
  rw [diagonalZonotope_eq,spreadCube_decompose,measure_union hd
    (MeasurableSet.iUnion maxPiece_measurable)]
  have hpair : Pairwise (fun i j : Fin (n+1) => Disjoint (maxPiece i) (maxPiece j)) :=
    fun _ _ e => maxPiece_disjoint e
  rw [measure_iUnion hpair maxPiece_measurable]
  simp only [nonpositiveCube,Real.volume_Icc_pi,volume_maxPiece]
  norm_num [tsum_fintype, Finset.sum_const,Finset.prod_const,Fintype.card_fin,
    add_mul, two_mul]
  ac_rfl

#print axioms volume_diagonalZonotope
#print axioms spreadCube_decompose
#print axioms maxPiece_disjoint
end OSP.Brannen
