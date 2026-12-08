import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

namespace OSP.PalCircumcontact
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def MinWidthAtLeast (K : Set Space) (w : ℝ) : Prop :=
  ∀ u : Space, ‖u‖=1 → ∃ x ∈ K, ∃ y ∈ K, w≤⟪u,x-y⟫

def DirectionalWidth (K : Set Space) (u : Space) : ℝ :=
  sSup ((fun p : Space × Space => ⟪u,p.1-p.2⟫) '' (K ×ˢ K))

theorem minWidth_iff_directional {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty) (w : ℝ) :
    MinWidthAtLeast K w ↔ ∀ u : Space, ‖u‖=1 → w≤DirectionalWidth K u := by
  have ha (u : Space) : ∃ x ∈ K, ∃ y ∈ K, DirectionalWidth K u=⟪u,x-y⟫ ∧
      ∀ a ∈ K, ∀ b ∈ K, ⟪u,a-b⟫≤DirectionalWidth K u := by
    let F := fun p : Space × Space => ⟪u,p.1-p.2⟫
    have hf : Continuous F := by unfold F; fun_prop
    obtain ⟨p,hp,hm⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn) hf.continuousOn
    have he : DirectionalWidth K u=F p := by
      apply le_antisymm
      · apply csSup_le (Nonempty.image _ (hn.prod hn))
        rintro _ ⟨q,hq,rfl⟩
        exact hm hq
      · apply le_csSup ((hc.prod hc).image hf).bddAbove
        exact ⟨p,hp,rfl⟩
    refine ⟨p.1,hp.1,p.2,hp.2,he,?_⟩
    intro a ha b hb
    exact (hm (show (a,b) ∈ K ×ˢ K from ⟨ha,hb⟩)).trans_eq he.symm
  constructor
  · intro h u hu
    obtain ⟨x,hx,y,hy,hw⟩ := h u hu
    obtain ⟨a,ha,b,hb,he,hbnd⟩ := ha u
    exact hw.trans (hbnd x hx y hy)
  · intro h u hu
    obtain ⟨x,hx,y,hy,he,hm⟩ := ha u
    exact ⟨x,hx,y,hy,(h u hu).trans_eq he⟩

theorem scale_minWidth (K : Set Space) (w : ℝ) (hw : 0<w) (h : MinWidthAtLeast K w) :
    MinWidthAtLeast ((fun x : Space => w⁻¹ • x) '' K) 1 := by
  intro u hu
  obtain ⟨x,hx,y,hy,hxy⟩ := h u hu
  exact ⟨w⁻¹ • x,⟨x,hx,rfl⟩,w⁻¹ • y,⟨y,hy,rfl⟩,by
    rw [← smul_sub,real_inner_smul_right,← div_eq_inv_mul]
    exact (le_div_iff₀ hw).2 (by simpa using hxy)⟩

theorem concentric_ball {K : Set Space} (hK : Convex ℝ K) (hclosed : IsClosed K)
    (w R : ℝ) (hwidth : MinWidthAtLeast K w) (hball : K ⊆ closedBall 0 R) :
    closedBall 0 (w-R) ⊆ K := by
  intro z hz
  by_contra hnot
  obtain ⟨L,c,hL,hc⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ) hK hclosed hnot
  let v : Space := (InnerProductSpace.toDual ℝ Space).symm L
  have hv (x : Space) : L x = ⟪v,x⟫ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun F : StrongDual ℝ Space => F x) (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have hsep : ∀ x ∈ K, ⟪v,x⟫ < ⟪v,z⟫ := by
    intro x hx
    rw [← hv,← hv]
    exact (hL x hx).trans hc
  have hV0 : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro h0
    let u : Space := EuclideanSpace.single (0 : Fin 3) 1
    have hu : ‖u‖=1 := by simp [u]
    obtain ⟨p,hp,q,hq,hw⟩ := hwidth u hu
    have hbad := hsep p hp
    rw [h0,inner_zero_left,inner_zero_left] at hbad
    exact (lt_irrefl _ hbad)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_of_nonneg hV0.le,hV0.ne']
  obtain ⟨x,hx,y,hy,hxy⟩ := hwidth u hu
  have hm : ‖y‖≤R := by simpa [Metric.mem_closedBall,dist_zero_right] using hball hy
  have h₁ : w-R≤⟪u,x⟫ := by
    have h₂ := real_inner_le_norm (-u) y
    rw [inner_neg_left,norm_neg,hu,one_mul] at h₂
    rw [inner_sub_right] at hxy
    linarith only [h₂,hm,hxy]
  have h₂ : ⟪u,z⟫≤w-R := by
    have h := real_inner_le_norm u z
    rw [hu,one_mul] at h
    exact h.trans (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
  have h₃ : ⟪u,x⟫ < ⟪u,z⟫ := by
    dsimp only [u]
    rw [real_inner_smul_left,real_inner_smul_left]
    exact mul_lt_mul_of_pos_left (hsep x hx) (inv_pos.mpr hV0)
  exact (not_lt_of_ge (h₂.trans h₁)) h₃

#print axioms minWidth_iff_directional
#print axioms concentric_ball
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

def farthest (K : Set Space) (c : Space) : ℝ := sSup ((fun x => dist c x) '' K)

theorem farthest_exists {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty) (c : Space) :
    ∃ p ∈ K, dist c p=farthest K c ∧ ∀ x ∈ K, dist c x≤farthest K c := by
  have he : Continuous fun x : Space => dist c x := continuous_const.dist continuous_id
  obtain ⟨p,hp,hM⟩ := hc.exists_isMaxOn hn he.continuousOn
  have h : farthest K c=dist c p := by
    apply le_antisymm
    · exact csSup_le (hn.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hM hx)
    · exact le_csSup (hc.image he).bddAbove ⟨p,hp,rfl⟩
  exact ⟨p,hp,h.symm,fun x hx => (hM hx).trans_eq h.symm⟩

theorem farthest_le_iff {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty) (c : Space) (r : ℝ) :
    farthest K c≤r ↔ ∀ x ∈ K, dist c x≤r := by
  obtain ⟨p,hp,he,hm⟩ := farthest_exists hc hn c
  exact ⟨fun h x hx => (hm x hx).trans h,fun h => he ▸ h p hp⟩

theorem farthest_lipschitz {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty) :
    LipschitzWith 1 (farthest K) := by
  apply LipschitzWith.of_dist_le_mul
  intro c d
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have hl (a b : Space) : farthest K a ≤ dist a b+farthest K b := by
    apply (farthest_le_iff hc hn a _).2
    obtain ⟨p,hp,hq,hm⟩ := farthest_exists hc hn b
    intro x hx
    exact (dist_triangle a b x).trans (add_le_add_right (hm x hx) _)
  have h₁ := hl c d
  have h₂ := hl d c
  rw [dist_comm d c] at h₂
  constructor <;> linarith only [h₁,h₂]

theorem enclosingCenter_exists {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ c : Space, ∀ d : Space, farthest K c ≤ farthest K d := by
  obtain ⟨p,hp⟩ := hn
  let R := farthest K p
  have hR : 0≤R := by
    obtain ⟨z,hz,hz',hm⟩ := farthest_exists hc ⟨p,hp⟩ p
    change 0≤farthest K p; rw [← hz']; exact dist_nonneg
  have hpB : p ∈ closedBall p R := mem_closedBall_self hR
  obtain ⟨c,hcB,hm⟩ := (isCompact_closedBall p R).exists_isMinOn
    ⟨p,hpB⟩ (farthest_lipschitz hc ⟨p,hp⟩).continuous.continuousOn
  refine ⟨c,?_⟩
  intro d
  by_cases hd : d ∈ closedBall p R
  · exact hm hd
  · have hdist : R < dist d p := lt_of_not_ge hd
    obtain ⟨_,_,_,hmd⟩ := farthest_exists hc ⟨p,hp⟩ d
    exact (hm hpB).trans (hdist.le.trans (hmd p hp))

#print axioms enclosingCenter_exists
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric
open scoped BigOperators
noncomputable section

def paddedHull (S : Set Space) (k : ℕ) : Set Space :=
  (fun p : (Fin k → ℝ) × (Fin k → Space) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin k) ×ˢ Set.pi Set.univ (fun _ => S))

theorem compact_convexHull3 {S : Set Space} (hc : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  have hEq : convexHull ℝ S = ⋃ k : Fin 5, paddedHull S k := by
    ext x
    constructor
    · intro hx
      obtain ⟨J,inst,z,w,hz,hi,hw,hws,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI := inst
      let k := Fintype.card J
      have hk : k<5 := by
        have hw := hi.card_le_finrank_succ
        have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 3 := by
          simpa [Space] using (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
        omega
      let e := Fintype.equivFin J
      refine Set.mem_iUnion.mpr ⟨⟨k,hk⟩,⟨(w ∘ e.symm,z ∘ e.symm),⟨?_,?_⟩,?_⟩⟩
      · refine ⟨fun i => (hw _).le,?_⟩
        exact (Fintype.sum_equiv e w (w ∘ e.symm) (by simp)).symm.trans hws
      · intro i hi
        exact hz ⟨e.symm i,rfl⟩
      · exact (Fintype.sum_equiv e (fun i => w i • z i)
          (fun i => (w ∘ e.symm) i • (z ∘ e.symm) i) (by simp)).symm.trans hx'
    · intro hx
      obtain ⟨k,p,⟨hp,hp'⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hp.1 i) hp.2
        (fun i _ => subset_convexHull ℝ S (hp' i (Set.mem_univ _)))
  rw [hEq]
  apply isCompact_iUnion
  intro k
  unfold paddedHull
  apply IsCompact.image ((isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi (fun _ => hc)))
  fun_prop

#print axioms compact_convexHull3
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

def contacts (K : Set Space) (R : ℝ) : Set Space :=
  K ∩ {x | ‖x‖=R}

theorem contacts_compact {K : Set Space} (hc : IsCompact K) (R : ℝ) :
    IsCompact (contacts K R) :=
  hc.inter_right (isClosed_eq continuous_norm continuous_const)

theorem balance_contacts {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty)
    (hcenter : ∀ z : Space, farthest K 0≤farthest K z) :
    (0:Space) ∈ convexHull ℝ (contacts K (farthest K 0)) := by
  let R := farthest K 0
  let S := contacts K R
  have hScomp : IsCompact S := contacts_compact hc R
  have hH : IsClosed (convexHull ℝ S) := (compact_convexHull3 hScomp).isClosed
  obtain ⟨p,hp,hpR,hAll⟩ := farthest_exists hc hn 0
  have hpS : p ∈ S := ⟨hp,by simpa [dist_zero_left,R] using hpR⟩
  have hR0 : 0≤R := by change 0≤farthest K 0; rw [← hpR]; exact dist_nonneg
  by_contra hnot
  obtain ⟨L,z,hz,hgood⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℝ) (convex_convexHull ℝ S) hH hnot
  have hz0 : 0<z := by simpa using hz
  let v : Space := (InnerProductSpace.toDual ℝ Space).symm L
  have hv (x : Space) : L x = ⟪v,x⟫ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun F : StrongDual ℝ Space => F x) (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have hsep : ∀ x ∈ S, z < ⟪v,x⟫ := by
    intro x hx
    rw [← hv]
    exact hgood x (subset_convexHull ℝ S hx)
  have hv0 : 0<‖v‖ := by
    apply norm_pos_iff.mpr
    intro hvz
    have hbad := hsep p hpS
    rw [hvz,inner_zero_left] at hbad
    linarith only [hbad,hz0]
  let bad := K ∩ {x | ⟪v,x⟫≤z}
  have hCb : IsCompact bad := hc.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hBound (x : Space) (hx : x ∈ K) : ‖x‖≤R := by simpa [dist_zero_left,R] using hAll x hx
  have hGap : ∃ r : ℝ, r<R ∧ ∀ x ∈ bad, ‖x‖≤r := by
    by_cases hB : bad.Nonempty
    · obtain ⟨q,hqb,hMax⟩ := hCb.exists_isMaxOn hB continuous_norm.continuousOn
      have hqr : ‖q‖ < R := lt_of_le_of_ne (hBound q hqb.1) (by
        intro he
        exact not_lt_of_ge hqb.2 (hsep q ⟨hqb.1,he⟩))
      exact ⟨‖q‖,hqr,fun x hx => hMax hx⟩
    · exact ⟨R-1,by linarith,fun x hx => (hB ⟨x,hx⟩).elim⟩
  obtain ⟨r,hr,hrb⟩ := hGap
  let t := min (z/‖v‖^2) ((R-r)/(2*‖v‖))
  have ht0 : 0<t := lt_min (div_pos hz0 (by positivity)) (div_pos (sub_pos.mpr hr) (by positivity))
  have ht₁ : t*‖v‖^2 ≤ z := (le_div_iff₀ (pow_pos hv0 2)).1 (min_le_left _ _)
  have ht₂ : t*(2*‖v‖) ≤ R-r := (le_div_iff₀ (by positivity : 0<2*‖v‖)).1 (min_le_right _ _)
  have hShr (x : Space) (hx : x ∈ K) : dist (t • v) x < R := by
    rw [dist_comm,dist_eq_norm]
    by_cases hB : x ∈ bad
    · apply (norm_sub_le _ _).trans_lt
      rw [norm_smul,Real.norm_of_nonneg ht0.le]
      linarith only [ht₂,hr,hrb x hB]
    · have hinner : z < ⟪v,x⟫ := lt_of_not_ge (fun h => hB ⟨hx,h⟩)
      apply (sq_lt_sq₀ (norm_nonneg _) hR0).1
      rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ht0.le,mul_pow,
        real_inner_smul_right,← real_inner_comm x v]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hBound x hx) 2
      have ht₁' := mul_le_mul_of_nonneg_left ht₁ ht0.le
      have hz' := mul_lt_mul_of_pos_left hinner ht0
      have htz := mul_pos hz0 ht0
      nlinarith only [hsq,ht₁',hz',htz]
  obtain ⟨q,hq,hqq,_⟩ := farthest_exists hc hn (t • v)
  have H := hcenter (t • v)
  exact (not_lt_of_ge (H.trans_eq hqq.symm)) (hShr q hq)

#print axioms balance_contacts
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric MeasureTheory
open scoped Pointwise RealInnerProductSpace
noncomputable section

def volume3 (K : Set Space) : ℝ := (MeasureTheory.volume K).toReal

def IsConvexBody3 (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

theorem volume3_scale (K : Set Space) (r : ℝ) (hr : 0≤r) :
    volume3 ((fun x : Space => r • x) '' K)=r^3*volume3 K := by
  change (volume (r • K)).toReal=_
  rw [Measure.addHaar_smul_of_nonneg _ hr, ENNReal.toReal_mul]
  simp [volume3,pow_nonneg hr]

theorem normalize_body (K : Set Space) (w : ℝ) (hw : 0<w) (hK : IsConvexBody3 K)
    (hW : MinWidthAtLeast K w) :
    ∃ L : Set Space, IsConvexBody3 L ∧ MinWidthAtLeast L 1 ∧ volume3 L=(w⁻¹)^3*volume3 K := by
  let L := w⁻¹ • K
  refine ⟨L,⟨?_,?_,?_⟩,scale_minWidth K w hw hW,volume3_scale K _ (inv_pos.mpr hw).le⟩
  · exact hK.1.image (continuous_const_smul _)
  · exact hK.2.1.smul _
  · let f := Homeomorph.smul (Units.mk0 (w⁻¹) (inv_ne_zero hw.ne')) (α := Space)
    have he : interior L = f '' interior K := by
      change interior (f '' K) = f '' interior K
      exact (f.image_interior K).symm
    rw [he]
    exact hK.2.2.image _

theorem pal_homogeneous_reduction (hUnit : ∀ K : Set Space, IsConvexBody3 K →
      MinWidthAtLeast K 1 → 569/2500 ≤ volume3 K)
    (K : Set Space) (hK : IsConvexBody3 K) (w : ℝ) (hw : 0<w) (hW : MinWidthAtLeast K w) :
    (569/2500)*w^3 ≤ volume3 K := by
  obtain ⟨L,hL,hWL,he⟩ := normalize_body K w hw hK hW
  have hb := hUnit L hL hWL
  rw [he,inv_pow,inv_mul_eq_div] at hb
  exact (le_div_iff₀ (pow_pos hw 3)).1 hb

#print axioms pal_homogeneous_reduction
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

theorem extract_contacts {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty)
    (hcenter : ∀ z : Space, farthest K 0≤farthest K z) :
    ∃ k : ℕ, 0<k ∧ k≤4 ∧ ∃ p : Fin k → Space, ∃ w : Fin k → ℝ,
      AffineIndependent ℝ p ∧ (∀ i, p i∈K ∧ ‖p i‖=farthest K 0 ∧ 0<w i) ∧
      (∑ i,w i)=1 ∧ (∑ i,w i • p i)=0 := by
  classical
  obtain ⟨J,inst,z,w,hz,hi,hw,hws,hx'⟩ := eq_pos_convex_span_of_mem_convexHull (balance_contacts hc hn hcenter)
  letI := inst
  let k := Fintype.card J
  have hpos : 0<k := by
    by_contra! hz
    have hJ : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card J=0)
    letI := hJ
    simp at hws
  have hk : k≤4 := by
    have hh := hi.card_le_finrank_succ
    have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 3 := by
      simpa [Space] using (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
    omega
  let e := Fintype.equivFin J
  refine ⟨k,hpos,hk,z ∘ e.symm,w ∘ e.symm,hi.comp_embedding e.symm.toEmbedding,?_,?_,?_⟩
  · intro i
    have hh : z (e.symm i) ∈ contacts K (farthest K 0) := hz ⟨e.symm i,rfl⟩
    exact ⟨hh.1,hh.2,hw _⟩
  · exact (Fintype.sum_equiv e w (w ∘ e.symm) (by simp)).symm.trans hws
  · exact (Fintype.sum_equiv e (fun i => w i • z i)
      (fun i => (w ∘ e.symm) i • (z ∘ e.symm) i) (by simp)).symm.trans hx'

theorem contact_row {I : Type*} [Fintype I] (p : I→Space) (w : I→ℝ) (R : ℝ)
    (hR : ∀ i, ‖p i‖=R) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) (i : I) :
    (∑ j, w j*‖p i-p j‖^2)=2*R^2 := by
  have he (j : I) : w j*‖p i-p j‖^2 = w j*(2*R^2)-2*⟪p i,w j • p j⟫ := by
    rw [norm_sub_sq_real, hR,hR,real_inner_smul_right]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [← inner_sum, hbal,inner_zero_right,hw]
  ring

theorem circumstance_jung_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : I→Space) (w : I→ℝ) (R d : ℝ) (hd : 0≤d)
    (hR : ∀ i, ‖p i‖=R) (hw : (∑ i,w i)=1) (hW : ∀ i, 0≤w i)
    (hbal : (∑ i,w i • p i)=0) (hdist : ∀ i j, ‖p i-p j‖≤d) :
    2*R^2 ≤ d^2*(1-(∑ i,(w i)^2)) := by
  have hb (i : I) : 2*R^2 ≤ d^2*(1-w i) := by
    rw [← contact_row p w R hR hw hbal i]
    have he : (∑ j, w j*‖p i-p j‖^2) = ∑ j ∈ (Finset.univ.erase i), w j*‖p i-p j‖^2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp
    have hwe : (∑ j ∈ (Finset.univ.erase i),w j) = 1-w i := by
      have he := Finset.sum_erase_add _ w (Finset.mem_univ i)
      rw [hw] at he
      linarith only [he]
    calc
      _ = ∑ j ∈ (Finset.univ.erase i), w j*‖p i-p j‖^2 := he
      _ ≤ ∑ j ∈ (Finset.univ.erase i), w j*d^2 :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist i j) 2) (hW j)
      _ = _ := by rw [← Finset.sum_mul,hwe]; ring
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (hb i) (hW i))
  have hr (i : I) : w i*(d^2*(1-w i)) = (w i-(w i)^2)*d^2 := by ring
  simp only [hr,← Finset.sum_mul,Finset.sum_sub_distrib,hw] at H
  simpa only [one_mul,mul_comm] using H

#print axioms extract_contacts
#print axioms circumstance_jung_bound
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

def deficit (p : Fin 4 → Space) (d : ℝ) (i j : Fin 4) : ℝ :=
  if i=j then 0 else 1-‖p i-p j‖^2/d^2

def xi (R d : ℝ) : ℝ := 3-8*R^2/d^2
def deficitSum (p : Fin 4 → Space) (d : ℝ) : ℝ := (∑ i, ∑ j, deficit p d i j)/2

theorem deficit_nonneg (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j, ‖p i-p j‖≤d) (i j : Fin 4) :
    0≤deficit p d i j := by
  unfold deficit
  split
  · rfl
  · rw [sub_nonneg]
    exact (div_le_iff₀ (pow_pos hd 2)).2 (by simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) (hp i j) 2)

theorem deficit_symm (p : Fin 4→Space) (d : ℝ) (i j : Fin 4) :
    deficit p d i j = deficit p d j i := by
  unfold deficit
  congr 1
  · exact propext eq_comm
  · rw [norm_sub_rev (p j) (p i)]

theorem deficit_row (p : Fin 4→Space) (w : Fin 4→ℝ) (R d : ℝ) (hd : 0<d)
    (hR : ∀ i, ‖p i‖=R) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0) (i : Fin 4) :
    w i+(∑ j,w j*deficit p d i j)=(1+xi R d)/4 := by
  have hpt (j : Fin 4) : w j*deficit p d i j =
      (w j-w j*‖p i-p j‖^2/d^2) - if j=i then w i else 0 := by
    by_cases h : i=j
    · subst j; simp [deficit]
    · simp [deficit,h,Ne.symm h]; ring
  simp only [hpt,Finset.sum_sub_distrib,← Finset.sum_div,contact_row p w R hR hw hbal i,
    hw,Finset.sum_ite_eq',Finset.mem_univ,if_true,xi]
  ring

theorem deficit_sum_bound (p : Fin 4→Space) (w : Fin 4→ℝ) (R d : ℝ) (hd : 0<d)
    (hR : ∀ i, ‖p i‖=R) (hw : (∑ i,w i)=1) (hW : ∀ i, 0≤w i)
    (hbal : (∑ i,w i • p i)=0) (hp : ∀ i j, ‖p i-p j‖≤d) (hξ : xi R d<1) :
    0≤xi R d ∧ 0≤deficitSum p d ∧ deficitSum p d ≤ 2*xi R d/(1-xi R d) := by
  let e := deficit p d
  let l := (1+xi R d)/4
  have he (i j) : 0≤e i j := deficit_nonneg p d hd hp i j
  have hrow i : w i+(∑ j,w j*e i j)=l := deficit_row p w R d hd hR hw hbal i
  have hcap (i : Fin 4) : w i≤l := by
    have hh : 0≤∑ j,w j*e i j := Finset.sum_nonneg fun j _ => mul_nonneg (hW j) (he i j)
    linarith only [hh,hrow i]
  have hsum : (∑ i, ∑ j,w j*e i j)=xi R d := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hrow i)
    simp only [Finset.sum_add_distrib, hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    dsimp [l] at hh
    linarith only [hh]
  have hsym : (∑ i, ∑ j,w i*e i j)=xi R d := by
    rw [Finset.sum_comm]
    simp only [show ∀ i j, e j i=e i j by intro i j; exact deficit_symm p d j i]
    exact hsum
  have hxy (i j : Fin 4) (hij : i≠j) : 1-2*l≤w i+w j := by
    have hRest : ((Finset.univ.erase i).erase j).card=2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    have hD := Finset.sum_le_sum (s := (Finset.univ.erase i).erase j) (fun k _ => hcap k)
    simp only [Finset.sum_const,nsmul_eq_mul,hRest,Nat.cast_ofNat] at hD
    have hsum' := Finset.sum_erase_add (Finset.univ.erase i) w (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩)
    have hsum'' := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
    rw [hw] at hsum''
    linarith only [hD,hsum',hsum'']
  have hbound : (1-2*l)*(∑ i,∑ j,e i j) ≤ 2*xi R d := by
    simp only [Finset.mul_sum]
    have hh : (∑ i,∑ j,(1-2*l)*e i j) ≤ ∑ i,∑ j,(w i+w j)*e i j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hij : i=j
      · subst j; simp [e,deficit]
      · exact mul_le_mul_of_nonneg_right (hxy i j hij) (he i j)
    simpa only [add_mul,Finset.sum_add_distrib,hsum,hsym,two_mul] using hh
  refine ⟨by rw [← hsum]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hW j) (he i j))),?_,?_⟩
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => he i j))) (by norm_num)
  · apply (le_div_iff₀ (sub_pos.mpr hξ)).2
    dsimp [l,deficitSum] at hbound ⊢
    nlinarith only [hbound]

#print axioms deficit_sum_bound
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Metric Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

def C569 : ℝ := 569/2500
def D569 : ℝ := 3*Real.sqrt 3*C569

theorem D569_bounds : (11826442914/10^10:ℝ) ≤ D569 ∧ D569 ≤ (11826442915/10^10:ℝ) := by
  have hS : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have hs : (0:ℝ)≤Real.sqrt 3 := Real.sqrt_nonneg _
  constructor
  · unfold D569 C569
    have hh : (11826442914/10^10:ℝ)/(3*(569/2500)) ≤ Real.sqrt 3 := by
      apply (sq_le_sq₀ (by positivity) hs).1
      rw [hS]
      norm_num
    linarith only [hh]
  · unfold D569 C569
    have hh : Real.sqrt 3 ≤ (11826442915/10^10:ℝ)/(3*(569/2500)) := by
      apply (sq_le_sq₀ hs (by positivity)).1
      rw [hS]
      norm_num
    linarith only [hh]

theorem weights_sq_lower {k : ℕ} (w : Fin k→ℝ) (hk : 0<k) (hw : (∑ i,w i)=1) :
    (1/(k:ℝ)) ≤ ∑ i,(w i)^2 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  let m := (1/(k:ℝ))
  have hM : m*(k:ℝ)=1 := by dsimp [m]; field_simp
  have hh : 0≤∑ i,(w i-m)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  simp only [show ∀ i,(w i-m)^2=(w i)^2-2*m*w i+m^2 from fun i => by ring,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hw,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  nlinarith only [hh,hM,show m^2*(k:ℝ)=m by
    rw [pow_two,mul_assoc,hM,mul_one]]

theorem four_contact_gate {k : ℕ} (hk : 0<k) (hk4 : k≤4) (w : Fin k → ℝ)
    (hw : (∑ i,w i)=1) (R d : ℝ) (hd : 0<d)
    (hdD : d<D569) (hR : 1-D569/4<R)
    (hJ : 2*R^2≤d^2*(1-∑ i, (w i)^2)) :
    k=4 ∧ 23/20<d ∧ 0≤xi R d ∧ xi R d < 3249/20000 := by
  obtain ⟨hDlo,hDhi⟩ := D569_bounds
  let Dhi : ℝ := 11826442915/10^10
  let Rlo : ℝ := 1-Dhi/4
  have hRlo : Rlo<R := by dsimp [Rlo,Dhi]; linarith only [hR,hDhi]
  have hRlo0 : 0<Rlo := by norm_num [Rlo,Dhi]
  have hR0 : 0<R := hRlo0.trans hRlo
  have hdHi : d<Dhi := hdD.trans_le hDhi
  have hd2 := pow_le_pow_left₀ hd.le hdHi.le 2
  have hR2 := pow_le_pow_left₀ hRlo0.le hRlo.le 2
  have hWL := weights_sq_lower w hk hw
  have hweight (j : ℕ) (hjk : k≤j) (hj : 0<j) : 2*R^2 ≤ d^2*(1-1/(j:ℝ)) := by
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    have hjR : (0:ℝ)<j := by exact_mod_cast hj
    have hkj : (k:ℝ)≤j := by exact_mod_cast hjk
    have hm := (one_div_le_one_div_of_le hkR hkj).trans hWL
    exact hJ.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) (sq_nonneg _))
  have hkE : k=4 := by
    by_contra! hkN
    have hb := hweight 3 (by omega) (by decide)
    dsimp [Rlo,Dhi] at hd2 hR2
    norm_num at hd2 hR2 hb
    linarith only [hb,hd2,hR2]
  have hb := hweight 4 hk4 (by decide)
  norm_num at hb
  have hdL : 23/20<d := by
    by_contra! hn
    have hb2 := pow_le_pow_left₀ hd.le hn 2
    dsimp [Rlo,Dhi] at hR2
    norm_num at hR2 hb2
    linarith only [hb,hR2,hb2]
  refine ⟨hkE,hdL,?_,?_⟩
  · unfold xi
    have hh : 8*R^2/d^2 ≤ 3 := (div_le_iff₀ (pow_pos hd 2)).2 (by linarith only [hb])
    linarith only [hh]
  · unfold xi
    have hh : ((3:ℝ)-3249/20000)<8*R^2/d^2 := (lt_div_iff₀ (pow_pos hd 2)).2 (by
      dsimp [Rlo,Dhi] at hd2 hR2
      norm_num at hd2 hR2
      linarith only [hd2,hR2])
    linarith only [hh]

#print axioms four_contact_gate
end
end OSP.PalCircumcontact
