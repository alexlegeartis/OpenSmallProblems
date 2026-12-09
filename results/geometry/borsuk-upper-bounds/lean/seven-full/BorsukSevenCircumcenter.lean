import BorsukSevenHighContactHull
open scoped BigOperators
open Set Metric
namespace OSP.Borsuk

theorem exists_minimum_enclosing_ball_seven {A : Set E7} (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ c : E7, ∃ r : ℝ, (0 ≤ r) ∧ (∀ x∈A, dist x c ≤ r) ∧
      (∃ x∈A, dist x c = r) ∧ (∀ d : E7, ∃ y∈A, r ≤ dist y d) := by
  classical
  have ex (c : E7) : ∃ y∈A, ∀ x∈A, dist x c ≤ dist y c := by
    obtain ⟨y,hy,hm⟩ := hA.exists_isMaxOn hne ((continuous_id.dist continuous_const).continuousOn :
      ContinuousOn (fun x : E7 => dist x c) A)
    exact ⟨y,hy,fun x hx=>hm hx⟩
  let pt (c : E7) := Classical.choose (ex c)
  have hpt (c : E7) : pt c∈A ∧ ∀ x∈A, dist x c ≤ dist (pt c) c :=
    Classical.choose_spec (ex c)
  let R (c : E7) := dist (pt c) c
  have hR (c d : E7) : R c ≤ R d + dist c d := by
    calc
      R c = dist (pt c) c := rfl
      _ ≤ dist (pt c) d + dist d c := dist_triangle _ _ _
      _ ≤ R d + dist c d := by rw [dist_comm d c]; exact add_le_add_left ((hpt d).2 _ (hpt c).1) _
  have hcR : Continuous R := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro c d
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    have hh := hR d c
    rw [dist_comm d c] at hh
    constructor <;> linarith [hR c d]
  obtain ⟨a,ha⟩ := hne
  have hball : a ∈ closedBall a (R a) := by simp [R, dist_nonneg]
  obtain ⟨c,hc,hmin⟩ := (isCompact_closedBall a (R a)).exists_isMinOn ⟨a,hball⟩ hcR.continuousOn
  refine ⟨c,R c,dist_nonneg,(hpt c).2,⟨pt c,(hpt c).1,rfl⟩,?_⟩
  intro d
  refine ⟨pt d,(hpt d).1,?_⟩
  change R c ≤ R d
  by_cases hd : d∈closedBall a (R a)
  · exact hmin hd
  · have hh : R a < dist d a := lt_of_not_ge hd
    rw [dist_comm d a] at hh
    exact (hmin hball).trans (hh.le.trans ((hpt d).2 a ha))

theorem isCompact_convexHull_seven {A : Set E7} (hA : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  classical
  let F (m : ℕ) (z : (Fin m → ℝ) × (Fin m → E7)) := ∑ i, z.1 i • z.2 i
  let S (m : ℕ) := (stdSimplex ℝ (Fin m)) ×ˢ (Set.univ.pi fun _ : Fin m => A)
  have hF (m : ℕ) : Continuous (F m) := by unfold F; fun_prop
  have hS (m : ℕ) : IsCompact (S m) :=
    (isCompact_stdSimplex ℝ (Fin m)).prod (by
      rw [show (Set.univ.pi fun _ : Fin m => A) = {x | ∀ i, x i ∈ A} by ext x; simp [Set.mem_pi]]
      exact isCompact_pi_infinite fun _=>hA)
  have heq : convexHull ℝ A = ⋃ m ∈ {n : ℕ | n ≤ 8}, F m '' S m := by
    ext x; constructor
    · intro hx
      obtain ⟨I, _, p, w, hp, ha, hw, hW, hc⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hi : Nonempty I := by
        by_contra! hn
        have hz : (∑ j,w j)=0 := Finset.sum_eq_zero fun j _ => (hn.false j).elim
        linarith only [hW,hz]
      letI := hi
      let m := Fintype.card I
      let σ : Fin m ≃ I := (Fintype.equivFin I).symm
      have hdim := ha.finrank_vectorSpan_add_one
      have hdimle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ 7 := by
        simpa [E7] using Submodule.finrank_le (vectorSpan ℝ (Set.range p))
      have hm : m ≤ 8 := by dsimp [m]; omega
      refine mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨hm,⟨(w ∘ σ,p ∘ σ),⟨⟨?_,?_⟩,?_⟩,?_⟩⟩⟩
      · exact fun i => (hw (σ i)).le
      · simpa [σ.sum_comp w] using hW
      · exact fun i _ => hp ⟨σ i,rfl⟩
      · simpa [F,Function.comp_def,σ.sum_comp (fun i=>w i • p i)] using hc
    · intro hx
      simp only [mem_iUnion] at hx
      obtain ⟨m,_,⟨w,z⟩,⟨hw,hz⟩,hx⟩ := hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i=>hz i (mem_univ i)) hx
  rw [heq]
  exact (finite_le_nat 8).isCompact_biUnion fun m _ => (hS m).image (hF m)

#print axioms exists_minimum_enclosing_ball_seven
#print axioms isCompact_convexHull_seven
end OSP.Borsuk
