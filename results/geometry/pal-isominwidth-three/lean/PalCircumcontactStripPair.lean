import PalCircumcontactStripGeometry
import PalCircumcontactPhysicalEdge
import PalCircumcontactEdgeScalar

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

def stripExterior (K : Set Space) (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) (i : Fin 3) : Set Space :=
  K ∩ {x | stripEdgeLevel p d hM w i 1 < ⟪stripUnit p d hM i,x⟫_ℝ ∨
    ⟪stripUnit p d hM i,x⟫_ℝ < stripEdgeLevel p d hM w i (-1)}

theorem stripExterior_measurable (K : Set Space) (hK : MeasurableSet K)
    (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) (i : Fin 3) :
    MeasurableSet (stripExterior K p d hM w i) := by
  have hc : Continuous fun x : Space => ⟪stripUnit p d hM i,x⟫_ℝ := by fun_prop
  exact hK.inter ((hc.measurable measurableSet_Ioi).union (hc.measurable measurableSet_Iio))

theorem gramCross_swap (a b : Space) : gramCross a b=gramCross b a := by
  unfold gramCross
  rw [mul_comm,real_inner_comm a b]

theorem gramCross_eq_norm (a b : Space) : gramCross a b=‖crossEuclidean3 a b‖ := by
  unfold gramCross
  rw [←cross_norm_eq_Gram,Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 1300000 in
theorem strip_exterior_volume (hTri : PlanarTriangleArea) (hs : UnitSimplexVolume3)
    (K : Set Space) (hKm : IsCompact K) (hK : Convex ℝ K) (hW : MinWidthAtLeast K 1)
    (p : Fin 4→Space) (hpK : ∀ i,p i∈K) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d<1)
    (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (i : Fin 3) (hWidth : stripWidth p d hM i≤1) :
    volume3 (tetraOf p)*edgeF (stripWidth p d hM i)≤volume3 (stripExterior K p d hM w i) := by
  let u := stripUnit p d hM i
  let H := stripWidth p d hM i
  let U := stripEdgeLevel p d hM w i 1
  let L := stripEdgeLevel p d hM w i (-1)
  let a := p (ePairPlus i).1
  let b := p (ePairPlus i).2
  let c := p (ePairMinus i).1
  let d' := p (ePairMinus i).2
  let C := gramCross (b-a) (d'-c)
  let V := volume3 (tetraOf p)
  have he : U-L=H := strip_levels_diff p d hM w i
  have hH : 0<H := strip_width_pos p d hd hM i
  have hn : ‖u‖=1 := stripUnit_norm p d hd hM i
  have hC : C*H=6*V := by
    dsimp [C,a,b,c,d',H,V]
    rw [gramCross_eq_norm]
    exact strip_cross_width_volume hs p d hd hp hM hE i
  have hCn : 0≤C := Real.sqrt_nonneg _
  have hVn : 0≤V := ENNReal.toReal_nonneg
  have hCI : C/6=V/H := (eq_div_iff hH.ne').2 (by nlinarith only [hC])
  obtain ⟨x,hx,y,hy,hxy⟩ := hW u hn
  rw [inner_sub_right] at hxy
  let Ω := K∩{x : Space | U<⟪u,x⟫_ℝ}
  let Ψ := K∩{x : Space | ⟪u,x⟫_ℝ<L}
  let Δ := max 0 (⟪u,x⟫_ℝ-U)
  let Δ' := max 0 (L-⟪u,y⟫_ℝ)
  have hΔ : 0≤Δ := le_max_left _ _
  have hΔ' : 0≤Δ' := le_max_left _ _
  have heS : 1-H≤Δ+Δ' := by
    have h1 : ⟪u,x⟫_ℝ-U≤Δ := le_max_right _ _
    have h2 : L-⟪u,y⟫_ℝ≤Δ' := le_max_right _ _
    linarith only [he,h1,h2,hxy]
  obtain ⟨ha,hb,hc,hd'⟩ := strip_ends_physical p d hd hM w hw hbal i
  change ⟪u,a⟫_ℝ=U at ha
  change ⟪u,b⟫_ℝ=U at hb
  change ⟪u,c⟫_ℝ=L at hc
  change ⟪u,d'⟫_ℝ=L at hd'
  have hΩ : ENNReal.ofReal ((V/H)*edgeG H Δ)≤volume Ω := by
    by_cases hΔp : 0<Δ
    · have hΔE : Δ=⟪u,x⟫_ℝ-U := max_eq_right (by
        by_contra! hh
        exact (ne_of_gt hΔp) (max_eq_left hh.le))
      have HH := physical_opposite_edge_cap hTri K hK hKm u hn a b c d' x U H Δ hH hΔp
        (hpK _) (hpK _) (hpK _) (hpK _) hx ha hb (hc.trans (by linarith only [he]))
        (hd'.trans (by linarith only [he])) (by linarith only [hΔE])
      unfold edgeG
      rw [←hCI]
      convert HH using 2
      change C/6*(Δ^2/(H+Δ))=C*Δ^2/(6*(H+Δ))
      have hn0 : H+Δ≠0 := by positivity
      field_simp <;> ring
    · rw [le_antisymm (le_of_not_gt hΔp) hΔ]
      simp [edgeG]
  have hΨ : ENNReal.ofReal ((V/H)*edgeG H Δ')≤volume Ψ := by
    by_cases hΔp : 0<Δ'
    · have hΔE : Δ'=L-⟪u,y⟫_ℝ := max_eq_right (by
        by_contra! hh
        exact (ne_of_gt hΔp) (max_eq_left hh.le))
      have HH := physical_opposite_edge_cap hTri K hK hKm (-u) (by simpa using hn) c d' a b y (-L) H Δ' hH hΔp
        (hpK _) (hpK _) (hpK _) (hpK _) hy (by simpa only [inner_neg_left,hc])
        (by simpa only [inner_neg_left,hd']) (by rw [inner_neg_left,ha]; linarith only [he])
        (by rw [inner_neg_left,hb]; linarith only [he]) (by rw [inner_neg_left]; linarith only [hΔE])
      have hΨeq : K∩{x : Space | -L<⟪-u,x⟫_ℝ}=Ψ := by
        ext z
        change (z∈K ∧ -L<⟪-u,z⟫_ℝ) ↔ (z∈K ∧ ⟪u,z⟫_ℝ<L)
        rw [inner_neg_left,neg_lt_neg_iff]
      rw [hΨeq,gramCross_swap] at HH
      unfold edgeG
      rw [←hCI]
      convert HH using 2
      change C/6*(Δ'^2/(H+Δ'))=C*Δ'^2/(6*(H+Δ'))
      have hn0 : H+Δ'≠0 := by positivity
      field_simp <;> ring
    · rw [le_antisymm (le_of_not_gt hΔp) hΔ']
      simp [edgeG]
  have hcU : Continuous (fun x : Space => ⟪u,x⟫_ℝ) := by fun_prop
  have hΨm : MeasurableSet Ψ := hKm.measurableSet.inter (hcU.measurable measurableSet_Iio)
  have hDis : Disjoint Ω Ψ := by
    apply Set.disjoint_left.2
    intro x hx hy
    have h1 : U<⟪u,x⟫_ℝ := hx.2
    have h2 : ⟪u,x⟫_ℝ<L := hy.2
    linarith only [h1,h2,he,hH]
  have hEQ : Ω∪Ψ=stripExterior K p d hM w i := by
    ext x
    change ((x∈K ∧ U<⟪u,x⟫_ℝ) ∨ (x∈K ∧ ⟪u,x⟫_ℝ<L)) ↔ x∈K ∧ (U<⟪u,x⟫_ℝ ∨ ⟪u,x⟫_ℝ<L)
    tauto
  have hfin : volume (stripExterior K p d hM w i)≠⊤ :=
    ne_top_of_le_ne_top hKm.measure_lt_top.ne (measure_mono fun _ hh=>hh.1)
  have hh := add_le_add hΩ hΨ
  rw [←measure_union hDis hΨm,hEQ,←ENNReal.ofReal_add
    (mul_nonneg (div_nonneg hVn hH.le) (by unfold edgeG; positivity))
    (mul_nonneg (div_nonneg hVn hH.le) (by unfold edgeG; positivity))] at hh
  have hE2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hh
  have hB := mul_le_mul_of_nonneg_left (edge_cap_pair_scalar H Δ Δ' hH hWidth hΔ hΔ' heS)
    (div_nonneg hVn hH.le)
  have hE3 : V*edgeF H≤(V/H)*edgeG H Δ+(V/H)*edgeG H Δ' := by
    have he' : V/H*(H*edgeF H)=V*edgeF H := by field_simp
    rw [he',mul_add] at hB
    exact hB
  exact hE3.trans hE2

#print axioms strip_exterior_volume
end
end OSP.PalCircumcontact
