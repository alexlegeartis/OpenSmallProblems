import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

open Set Filter
open scoped Topology
namespace OSP.Barker

private theorem small_pos_preimage (K : Set ℂ) (f : ℝ → ℂ)
    (hf : Continuous f) (h0 : f 0 ∈ interior K) :
    ∃ t > 0, f t ∈ interior K := by
  have h := IsOpen.mem_nhds (isOpen_interior.preimage hf) (show 0 ∈ f ⁻¹' interior K from h0)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε/2,by positivity,hb ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0<ε/2)]
  linarith

structure PositiveArm (K : Set ℂ) (f : ℝ → ℝ → ℂ) where
  a : ℝ → ℝ
  pos : ∀ x, 0 < a x
  mem_iff : ∀ x t, 0≤t → (f x t ∈ K ↔ t≤a x)
  boundary : ∀ x, f x (a x) ∉ interior K
  continuous : Continuous a

noncomputable def positiveArmOf (K : Set ℂ) (hK : IsClosed K) (hc : Convex ℝ K)
    (f : ℝ → ℝ → ℂ) (hcx : ∀ t, Continuous (fun x => f x t))
    (hct : ∀ x, Continuous (f x))
    (hz : ∀ x, f x 0 ∈ interior K)
    (hAff : ∀ x t u : ℝ, f x (u*t) = (1-u) • f x 0 + u • f x t)
    (B : ℝ) (hB : ∀ x t, 0≤t → f x t ∈ K → t≤B) : PositiveArm K f := by
  classical
  let S : ℝ → Set ℝ := fun x => Icc 0 B ∩ (f x ⁻¹' K)
  have hcp x : IsCompact (S x) := isCompact_Icc.inter_right (hK.preimage (hct x))
  have hne x : (S x).Nonempty := by
    have hk : f x 0 ∈ K := interior_subset (hz x)
    exact ⟨0,⟨le_rfl,hB x 0 le_rfl hk⟩,hk⟩
  have exA (x : ℝ) : ∃ t ∈ S x, ∀ u ∈ S x, u ≤ t := by
    obtain ⟨t,ht,hmax⟩ := (hcp x).exists_isMaxOn (hne x) continuous_id.continuousOn
    exact ⟨t,ht,fun u hu => hmax hu⟩
  choose a hA ha using exA
  have hap : ∀ x, 0<a x := by
    intro x
    obtain ⟨t,ht,hft⟩ := small_pos_preimage K (f x) (hct x) (hz x)
    have hm : f x t ∈ K := interior_subset hft
    exact ht.trans_le (ha x t ⟨⟨ht.le,hB x t ht.le hm⟩,hm⟩)
  have hin (x t : ℝ) (ht : 0≤t) (hlt : t<a x) : f x t ∈ interior K := by
    let u := t/a x
    have hu : 0≤u := div_nonneg ht (hap x).le
    have hu' : 0<1-u := by dsimp [u]; rw [sub_pos,div_lt_one (hap x)]; exact hlt
    have hMul : u*a x=t := div_mul_cancel₀ _ (hap x).ne'
    have hh := hc.combo_interior_self_mem_interior (hz x) (hA x).2 hu' hu (by ring : (1-u)+u=1)
    rwa [← hAff, hMul] at hh
  have hiff (x t : ℝ) (ht : 0≤t) : f x t ∈ K ↔ t≤a x := by
    constructor
    · intro h
      exact ha x t ⟨⟨ht,hB x t ht h⟩,h⟩
    · intro h
      rcases h.eq_or_lt with h|h
      · rw [h]
        exact (hA x).2
      · exact interior_subset (hin x t ht h)
  have hb (x : ℝ) : f x (a x) ∉ interior K := by
    intro hi
    let g : ℝ → ℂ := fun t => f x (a x+t)
    have hg : Continuous g := (hct x).comp (continuous_const.add continuous_id)
    have h0 : g 0 ∈ interior K := by simpa [g] using hi
    obtain ⟨t,ht,hgt⟩ := small_pos_preimage K g hg h0
    have hpos : 0≤a x+t := by linarith [hap x]
    have hh := (hiff x (a x+t) hpos).mp (interior_subset hgt)
    linarith
  refine ⟨a,hap,hiff,hb,?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let s := a x - min (ε/2) (a x/2)
  let t := a x + ε
  have hd : 0 < min (ε/2) (a x/2) := lt_min (by positivity) (by linarith [hap x])
  have hs : 0≤s := by dsimp [s]; linarith [min_le_right (ε/2) (a x/2),hap x]
  have hslt : s<a x := sub_lt_self _ hd
  have ht : 0≤t := by dsimp [t]; linarith [hap x]
  have hIn : {y | f y s ∈ interior K} ∈ 𝓝 x :=
    (isOpen_interior.preimage (hcx s)).mem_nhds (hin x s hs hslt)
  have hOut : {y | f y t ∉ K} ∈ 𝓝 x :=
    (hK.isOpen_compl.preimage (hcx t)).mem_nhds (fun h => by linarith [(hiff x t ht).mp h])
  filter_upwards [hIn,hOut] with y hy hy'
  rw [Real.dist_eq,abs_lt]
  have hl := (hiff y s hs).mp (interior_subset hy)
  have hu := lt_of_not_ge (fun h : t≤a y => hy' ((hiff y t ht).mpr h))
  constructor
  · dsimp [s] at hl
    linarith [min_le_left (ε/2) (a x/2)]
  · dsimp [t] at hu
    linarith

#print axioms positiveArmOf
end OSP.Barker
