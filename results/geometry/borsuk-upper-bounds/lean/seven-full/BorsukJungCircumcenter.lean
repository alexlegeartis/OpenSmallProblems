import BorsukSevenHighContactHull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
open scoped BigOperators RealInnerProductSpace
open Set Metric
namespace OSP.Borsuk
variable {nDim : ℕ}
local notation "G" => EuclideanSpace ℝ (Fin nDim)

theorem exists_minimum_enclosing_ball_euclidean {A : Set G} (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ c : G, ∃ r : ℝ, (0 ≤ r) ∧ (∀ x∈A, dist x c ≤ r) ∧
      (∃ x∈A, dist x c = r) ∧ (∀ d : G, ∃ y∈A, r ≤ dist y d) := by
  classical
  have ex (c : G) : ∃ y∈A, ∀ x∈A, dist x c ≤ dist y c := by
    obtain ⟨y,hy,hm⟩ := hA.exists_isMaxOn hne ((continuous_id.dist continuous_const).continuousOn :
      ContinuousOn (fun x : G => dist x c) A)
    exact ⟨y,hy,fun x hx=>hm hx⟩
  let pt (c : G) := Classical.choose (ex c)
  have hpt (c : G) : pt c∈A ∧ ∀ x∈A, dist x c ≤ dist (pt c) c :=
    Classical.choose_spec (ex c)
  let R (c : G) := dist (pt c) c
  have hR (c d : G) : R c ≤ R d + dist c d := by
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

theorem isCompact_convexHull_euclidean {A : Set G} (hA : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  classical
  let F (m : ℕ) (z : (Fin m → ℝ) × (Fin m → G)) := ∑ i, z.1 i • z.2 i
  let S (m : ℕ) := (stdSimplex ℝ (Fin m)) ×ˢ (Set.univ.pi fun _ : Fin m => A)
  have hF (m : ℕ) : Continuous (F m) := by unfold F; fun_prop
  have hS (m : ℕ) : IsCompact (S m) :=
    (isCompact_stdSimplex ℝ (Fin m)).prod (by
      rw [show (Set.univ.pi fun _ : Fin m => A) = {x | ∀ i, x i ∈ A} by ext x; simp [Set.mem_pi]]
      exact isCompact_pi_infinite fun _=>hA)
  have heq : convexHull ℝ A = ⋃ m ∈ {n : ℕ | n ≤ (nDim+1)}, F m '' S m := by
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
      have hdimle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ nDim := by
        simpa  using Submodule.finrank_le (vectorSpan ℝ (Set.range p))
      have hm : m ≤ nDim+1 := by dsimp [m]; omega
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
  exact (finite_le_nat (nDim+1)).isCompact_biUnion fun m _ => (hS m).image (hF m)

theorem centered_enclosing_euclidean_contact_hull {A : Set G} {r : ℝ}
    (hA : IsCompact A) (hr : 0 < r) (hb : ∀ x∈A, ‖x‖ ≤ r)
    (hmin : ∀ d : G, ∃ y∈A, r ≤ ‖y-d‖) :
    (0:G) ∈ convexHull ℝ {x∈A | ‖x‖=r} := by
  classical
  by_contra! h0
  let K := {x∈A | ‖x‖=r}
  have hK : IsCompact K := hA.inter_right (isClosed_eq continuous_norm continuous_const)
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
    (isCompact_convexHull_euclidean hK).isClosed h0
  have hu' : 0 < u := by simpa using hu
  let v := (InnerProductSpace.toDual ℝ G).symm f
  have hv (x : G) : ⟪x,v⟫ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  let L := {x∈A | f x ≤ u/2}
  have hL : IsCompact L := hA.inter_right (isClosed_le f.continuous continuous_const)
  have gap : ∃ s : ℝ, s < r ∧ ∀ x∈L, ‖x‖ ≤ s := by
    by_cases h : L.Nonempty
    · obtain ⟨y,hy,hm⟩ := hL.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖y‖,lt_of_le_of_ne (hb y hy.1) ?_,fun x hx=>hm hx⟩
      intro heq
      have hh := hf y (subset_convexHull ℝ K ⟨hy.1,heq⟩)
      have hyy : f y ≤ u/2 := hy.2
      linarith
    · exact ⟨0,hr,fun x hx=>(h ⟨x,hx⟩).elim⟩
  obtain ⟨s,hs,hS⟩ := gap
  let t := min ((r-s)/(2*(‖v‖+1))) (u/(2*(‖v‖^2+1)))
  have ht : 0 < t := lt_min (div_pos (sub_pos.mpr hs) (by positivity))
    (div_pos hu' (by positivity))
  have hta : t * (2*(‖v‖+1)) ≤ r-s :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have htb : t * (2*(‖v‖^2+1)) ≤ u :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hta' : t * ‖v‖ < r-s := by nlinarith [mul_nonneg ht.le (norm_nonneg v)]
  have htb' : t * ‖v‖^2 < u := by nlinarith [mul_nonneg ht.le (sq_nonneg ‖v‖)]
  obtain ⟨x,hx,hxbig⟩ := hmin (t • v)
  have hnorm : ‖t • v‖=t*‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  by_cases hxl : f x ≤ u/2
  · have h1 := norm_sub_le x (t • v)
    have h2 := hS x ⟨hx,hxl⟩
    rw [hnorm] at h1
    linarith
  · have h1 := norm_sub_sq_real x (t • v)
    rw [real_inner_smul_right,hv,hnorm] at h1
    have h2 := (sq_le_sq₀ (norm_nonneg _) hr.le).2 (hb x hx)
    have h3 := (sq_le_sq₀ hr.le (norm_nonneg _)).2 hxbig
    have hx' : u/2 < f x := lt_of_not_ge hxl
    have hh := mul_pos ht (show 0 < 2*f x-t*‖v‖^2 by linarith)
    nlinarith only [h1,h2,h3,hh]

#print axioms centered_enclosing_euclidean_contact_hull
end OSP.Borsuk
