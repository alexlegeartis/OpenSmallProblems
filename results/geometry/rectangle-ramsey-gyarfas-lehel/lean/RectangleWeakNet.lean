import RectangleCore
namespace OSP.Rectangle
open Finset
open scoped BigOperators
noncomputable section
local instance (R : Rect) : DecidablePred R.mem := fun _ => Classical.propDecidable _

def pointMass (w : ℝ × ℝ → ℝ) (s : Finset (ℝ × ℝ)) : ℝ := ∑ p ∈ s, w p

def bbox (s : Finset (ℝ × ℝ)) (hs : s.Nonempty) : Rect := by
  classical
  exact ⟨(s.image Prod.fst).min' (hs.image _), (s.image Prod.fst).max' (hs.image _),
    (s.image Prod.snd).min' (hs.image _), (s.image Prod.snd).max' (hs.image _),
    min'_le_max' _ _, min'_le_max' _ _⟩

theorem mem_bbox {s : Finset (ℝ × ℝ)} (hs : s.Nonempty) {p : ℝ × ℝ} (hp : p ∈ s) :
    (bbox s hs).mem p := by
  classical
  have he₁ : p.1 ∈ s.image Prod.fst := mem_image_of_mem Prod.fst hp
  have he₂ : p.2 ∈ s.image Prod.snd := mem_image_of_mem Prod.snd hp
  exact ⟨min'_le _ _ he₁, le_max' _ _ he₁, min'_le _ _ he₂, le_max' _ _ he₂⟩

theorem bbox_inside {s : Finset (ℝ × ℝ)} (hs : s.Nonempty) (R : Rect)
    (hR : ∀ p ∈ s, R.mem p) {p : ℝ × ℝ} (hp : (bbox s hs).mem p) : R.mem p := by
  classical
  have hh : R.left ≤ (s.image Prod.fst).min' (hs.image _) := by
    refine le_min' _ _ _ (fun x hx => ?_)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (hR u hu).1
  have hh' : (s.image Prod.fst).max' (hs.image _) ≤ R.right := by
    refine max'_le _ _ _ (fun x hx => ?_)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (hR u hu).2.1
  have hv : R.bottom ≤ (s.image Prod.snd).min' (hs.image _) := by
    refine le_min' _ _ _ (fun x hx => ?_)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (hR u hu).2.2.1
  have hv' : (s.image Prod.snd).max' (hs.image _) ≤ R.top := by
    refine max'_le _ _ _ (fun x hx => ?_)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (hR u hu).2.2.2
  exact ⟨hh.trans hp.1, hp.2.1.trans hh', hv.trans hp.2.2.1, hp.2.2.2.trans hv'⟩

def PiercingWithConstant (B : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : ι → Rect) (k : ℝ),
    (∀ s : Finset ι, Independent F s → (s.card : ℝ) ≤ k) →
    ∃ T : Finset (ℝ × ℝ), (T.card : ℝ) ≤ B*k ∧ ∀ i, ∃ p ∈ T, (F i).mem p

theorem weak_net_from_linear_piercing {B ε : ℝ} (hB : PiercingWithConstant B)
    (hε : 0 < ε) (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hS : pointMass w S = 1) :
    ∃ T : Finset (ℝ × ℝ), (T.card : ℝ) ≤ B/ε ∧
      ∀ R : Rect, ε ≤ pointMass w (S.filter R.mem) → ∃ p ∈ T, R.mem p := by
  classical
  let pool := S.powerset.filter (fun s => s.Nonempty ∧ ε ≤ pointMass w s)
  let F : (↑pool : Type) → Rect := fun s => bbox s.1 (mem_filter.mp s.2).2.1
  have hpack (f : Finset (↑pool : Type)) (hf : Independent F f) : (f.card : ℝ) ≤ ε⁻¹ := by
    have hdis : (↑f : Set (↑pool : Type)).PairwiseDisjoint (fun s => s.1) := by
      intro i hi j hj hij
      apply disjoint_left.2
      intro p hp hq
      exact hf i hi j hj hij ⟨p, mem_bbox _ hp, mem_bbox _ hq⟩
    have hsub : f.biUnion (fun s => s.1) ⊆ S := by
      intro p hp
      obtain ⟨s,_,hp'⟩ := mem_biUnion.mp hp
      exact mem_powerset.mp (mem_filter.mp s.2).1 hp'
    have hsum : (f.card : ℝ)*ε ≤ 1 := by
      calc
        (f.card : ℝ)*ε = ∑ _s ∈ f, ε := by simp [nsmul_eq_mul]
        _ ≤ ∑ s ∈ f, pointMass w s.1 :=
          sum_le_sum (fun s _ => (mem_filter.mp s.2).2.2)
        _ = pointMass w (f.biUnion (fun s => s.1)) := by
          unfold pointMass
          exact (sum_biUnion hdis).symm
        _ ≤ pointMass w S := sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hw p hp)
        _ = 1 := hS
    rw [← one_div, le_div_iff₀ hε]
    exact hsum
  obtain ⟨T,hT,hPI⟩ := hB (↑pool : Type) F ε⁻¹ hpack
  refine ⟨T,by simpa [div_eq_mul_inv] using hT,fun R hR => ?_⟩
  let s := S.filter R.mem
  have hs : s.Nonempty := by
    by_contra! h
    have hzero : s = ∅ := by simpa using h
    have hr : ε ≤ pointMass w s := hR
    rw [hzero] at hr
    simp [pointMass] at hr
    exact (not_le_of_gt hε) hr
  have hpool : s∈pool := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hs,hR⟩
  obtain ⟨p,hp,hbox⟩ := hPI ⟨s,hpool⟩
  exact ⟨p,hp,bbox_inside hs R (fun x hx => (mem_filter.mp hx).2) hbox⟩

#print axioms weak_net_from_linear_piercing
end
end OSP.Rectangle
