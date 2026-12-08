import PalCircumcontactShape
import PalCircumcontactSurface

namespace OSP.PalCircumcontact
open Set Metric MeasureTheory
open scoped RealInnerProductSpace BigOperators Pointwise
noncomputable section

theorem farthest_vadd (K : Set Space) (hc : IsCompact K) (hn : K.Nonempty)
    (a z : Space) : farthest (a +ᵥ K) z = farthest K (z-a) := by
  have hc' : IsCompact (a +ᵥ K) := hc.image (continuous_const.add continuous_id)
  have hn' : (a +ᵥ K).Nonempty := hn.image _
  apply le_antisymm
  · apply (farthest_le_iff hc' hn' z _).2
    rintro _ ⟨x,hx,rfl⟩
    have e : dist z (a+x) = dist (z-a) x := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    change dist z (a+x) ≤ farthest K (z-a)
    rw [e]
    exact (farthest_le_iff hc hn (z-a) _).1 le_rfl x hx
  · apply (farthest_le_iff hc hn (z-a) _).2
    intro x hx
    have hmem : a+x ∈ a +ᵥ K := ⟨x,hx,rfl⟩
    have e : dist (z-a) x = dist z (a+x) := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    rw [e]
    exact (farthest_le_iff hc' hn' z _).1 le_rfl _ hmem

theorem translate_body (K : Set Space) (hK : IsConvexBody3 K)
    (hW : MinWidthAtLeast K 1) (a : Space) :
    IsConvexBody3 (a +ᵥ K) ∧ MinWidthAtLeast (a +ᵥ K) 1 ∧
      volume3 (a +ᵥ K)=volume3 K := by
  obtain ⟨hc,hcv,hi⟩ := hK
  refine ⟨⟨hc.image (continuous_const.add continuous_id), (convex_vadd a).2 hcv, ?_⟩, ?_, ?_⟩
  · let f : Space ≃ₜ Space := Homeomorph.addLeft a
    change (interior (f '' K)).Nonempty
    rw [← f.image_interior]
    exact hi.image _
  · intro u hu
    obtain ⟨x,hx,y,hy,hxy⟩ := hW u hu
    refine ⟨a+x,⟨x,hx,rfl⟩,a+y,⟨y,hy,rfl⟩,?_⟩
    rw [show a+x-(a+y)=x-y by abel]
    exact hxy
  · unfold volume3
    rw [measure_vadd]

theorem diam_exists_compact (K : Set Space) (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ d : ℝ, (∀ x∈K, ∀ y∈K, ‖x-y‖≤d) ∧ ∃ x∈K, ∃ y∈K, ‖x-y‖=d := by
  let f : Space × Space → ℝ := fun a => ‖a.1-a.2‖
  have hcont : Continuous f := (continuous_fst.sub continuous_snd).norm
  have hcomp : IsCompact (K ×ˢ K) := hc.prod hc
  have hne : (K ×ˢ K).Nonempty := hn.prod hn
  obtain ⟨pair,hpair,hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨f pair, ?_, ⟨pair.1,hpair.1,pair.2,hpair.2,rfl⟩⟩
  intro x hx y hy
  exact isMaxOn_iff.mp hmax (x,y) ⟨hx,hy⟩

/-- The full normalized geometric and scalar inputs at the entrance to the
cap and strip argument. All locations are in actual Euclidean three-space. -/
structure EntryData (K : Set Space) (d R : ℝ) (p : Fin 4 → Space) (w : Fin 4 → ℝ) : Prop where
  diam : ∀ x∈K, ∀ y∈K, ‖x-y‖ ≤ d
  diam_attains : ∃ x∈K, ∃ y∈K, ‖x-y‖=d
  small_diam : d < D569
  large_diam : 23/20 < d
  outer_radius : R=farthest K 0
  centered_ball : closedBall 0 (1-R) ⊆ K
  radius_lt_one : R<1
  small_ball : 1-R<D569/4
  affine : AffineIndependent ℝ p
  contacts : ∀ i, p i∈K ∧ ‖p i‖=R ∧ 0<w i
  sum : (∑ i,w i)=1
  balanced : (∑ i,w i • p i)=0
  xi_lo : 0≤xi R d
  xi_hi : xi R d < 3249/20000
  E_lo : 0≤deficitSum p d
  E_hi : deficitSum p d < 39/100
  matrix_gate :
    let E := deficitSum p d
    let ξ := xi R d
    let T := normSq3 (offShape p d)
    E/(2+E)≤ξ ∧ ξ≤E/2 ∧ (1-E)*(E/2-ξ)≤T ∧
      (1-E)*(E^2-4*T)/(2+E)^2 ≤ ξ-E/(2+E)

set_option maxHeartbeats 330000 in
theorem normalized_counterexample_entry (hPal : PlanarPal1921) (hSurface : CauchyMinkowski3)
    (K : Set Space) (hK : IsConvexBody3 K) (hW : MinWidthAtLeast K 1)
    (hsmall : volume3 K < C569) :
    ∃ (L : Set Space) (d R : ℝ) (p : Fin 4 → Space) (w : Fin 4 → ℝ),
      IsConvexBody3 L ∧ MinWidthAtLeast L 1 ∧ volume3 L=volume3 K ∧
      EntryData L d R p w := by
  classical
  have hn : K.Nonempty := hK.2.2.mono interior_subset
  obtain ⟨c,hc⟩ := enclosingCenter_exists hK.1 hn
  let L := -c +ᵥ K
  obtain ⟨hL,hWL,hvol⟩ := translate_body K hK hW (-c)
  change IsConvexBody3 L at hL
  change MinWidthAtLeast L 1 at hWL
  change volume3 L=volume3 K at hvol
  have hsmallL : volume3 L<C569 := by rw [hvol]; exact hsmall
  have hnL : L.Nonempty := hL.2.2.mono interior_subset
  have hcenter : ∀ z : Space, farthest L 0 ≤ farthest L z := by
    intro z
    change farthest (-c +ᵥ K) 0 ≤ farthest (-c +ᵥ K) z
    rw [farthest_vadd K hK.1 hn, farthest_vadd K hK.1 hn, sub_neg_eq_add, sub_neg_eq_add, zero_add]
    exact hc (z+c)
  obtain ⟨d,hdiam,hdiam_attains⟩ := diam_exists_compact L hL.1 hnL
  have hD : d<D569 := by
    obtain ⟨x,hx,y,hy,he⟩ := hdiam_attains
    have h := diameter_bound_from_planarPal hPal L hL.1 hL.2.1 hWL y x hy hx
    rw [he] at h
    exact h.trans_lt (mul_lt_mul_of_pos_left hsmallL (by positivity : 0 < 3*Real.sqrt 3))
  have hd : 0<d := by
    let u : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hu : ‖u‖=1 := by simp [u]
    obtain ⟨x,hx,y,hy,hw⟩ := hWL u hu
    have hb : ⟪u,x-y⟫ ≤ ‖x-y‖ := by
      calc
        _ ≤ |⟪u,x-y⟫| := le_abs_self _
        _ ≤ _ := by simpa [hu] using norm_inner_le_norm (𝕜 := ℝ) u (x-y)
    linarith only [hw,hb,hdiam x hx y hy]
  let R := farthest L 0
  obtain ⟨k,hk,hk4,p,w,hAff,hp,hsum,hbal⟩ := extract_contacts hL.1 hnL hcenter
  have hJ := circumstance_jung_bound p w R d hd.le (fun j => (hp j).2.1) hsum
    (fun j => (hp j).2.2.le) hbal (fun j l => hdiam _ (hp j).1 _ (hp l).1)
  have hR : R<1 := by
    have hS : 0≤∑ i,w i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h := mul_nonneg (sq_nonneg d) hS
    obtain ⟨_,hDhi⟩ := D569_bounds
    have hd3 : d < (6/5:ℝ) := hD.trans_le (hDhi.trans (by norm_num))
    have hdSq := pow_le_pow_left₀ hd.le hd3.le 2
    by_contra! hR
    have hR' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hR 2
    nlinarith only [hJ,h,hdSq,hR']
  have hOuter : L ⊆ closedBall 0 R := by
    intro z hz
    rw [mem_closedBall,dist_comm]
    exact (farthest_le_iff hL.1 hnL 0 R).1 le_rfl z hz
  have hInner : closedBall 0 (1-R) ⊆ L := concentric_ball hL.2.1 hL.1.isClosed 1 R hWL hOuter
  have hr : 1-R<D569/4 := by
    have h := inball_bound_from_surface hPal hSurface L hL.1 hL.2.1 hL.2.2 hWL 0 (1-R)
      (sub_nonneg.mpr hR.le) hInner
    change 4*(1-R)/Real.sqrt 3 ≤ 3*volume3 L at h
    have hp : 0<Real.sqrt (3:ℝ) := by positivity
    have hh := (div_le_iff₀ hp).1 h
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsmallL (by norm_num : (0:ℝ)<3)) hp
    unfold D569
    nlinarith only [hh,ht]
  obtain ⟨h4,hdlo,hξ0,hξ1⟩ := four_contact_gate hk hk4 w hsum R d hd hD (by linarith only [hr]) hJ
  subst k
  have hpdist (i j : Fin 4) : ‖p i-p j‖≤d := hdiam _ (hp i).1 _ (hp j).1
  have hξlt : xi R d < 1 := hξ1.trans (by norm_num)
  obtain ⟨_,hE0,hE⟩ := deficit_sum_bound p w R d hd (fun j => (hp j).2.1) hsum
    (fun j => (hp j).2.2.le) hbal hpdist hξlt
  have hEhi : deficitSum p d<39/100 := by
    have hpos : 0<1-xi R d := sub_pos.mpr hξlt
    have h : 2*xi R d/(1-xi R d)<(39/100:ℝ) := (div_lt_iff₀ hpos).2 (by linarith only [hξ1])
    exact hE.trans_lt h
  have hGate := shape_fractional_gate p w R d hd (fun j => (hp j).2.1) hsum hbal hpdist
    (hEhi.trans (by norm_num))
  exact ⟨L,d,R,p,w,hL,hWL,hvol,
    ⟨hdiam,hdiam_attains,hD,hdlo,rfl,hInner,hR,hr,hAff,hp,hsum,hbal,hξ0,hξ1,hE0,hEhi,hGate⟩⟩

#print axioms normalized_counterexample_entry
end
end OSP.PalCircumcontact
