import PalCircumcontactEdgeGram
import PalCircumcontactPhysical

namespace OSP.PalCircumcontact
open Set MeasureTheory Submodule
open scoped InnerProductSpace
noncomputable section
local notation "R3" => EuclideanSpace ℝ (Fin 3)

def gramCross (a b : R3) : ℝ := Real.sqrt (‖a‖^2*‖b‖^2-⟪a,b⟫_ℝ^2)

theorem chart_area_pair_eq (u : R3) (f : Module.finrank ℝ ((ℝ ∙ u : Submodule ℝ R3)ᗮ)=2)
    (a b : R3) (ha : ⟪u,a⟫_ℝ=0) (hb : ⟪u,b⟫_ℝ=0) :
    planarCross f ((ℝ ∙ u : Submodule ℝ R3)ᗮ.orthogonalProjectionOnto a)
      ((ℝ ∙ u : Submodule ℝ R3)ᗮ.orthogonalProjectionOnto b) = gramCross a b := by
  let F := (ℝ ∙ u : Submodule ℝ R3)ᗮ
  let x := F.orthogonalProjectionOnto a
  let y := F.orthogonalProjectionOnto b
  have hx : (x:R3)=a := congrArg Subtype.val
    (F.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a,mem_orthogonal_singleton_iff_inner_right.mpr ha⟩)
  have hy : (y:R3)=b := congrArg Subtype.val
    (F.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b,mem_orthogonal_singleton_iff_inner_right.mpr hb⟩)
  have h1 := planarCross_sq_gram f x y
  change (planarCross f x y)^2=‖(x:R3)‖^2*‖(y:R3)‖^2-⟪(x:R3),(y:R3)⟫_ℝ^2 at h1
  rw [hx,hy] at h1
  have hNon : 0≤planarCross f x y := abs_nonneg _
  unfold gramCross
  rw [←h1,Real.sqrt_sq hNon]

def orthShift (u : R3) (hu : ‖u‖=1) (o : (ℝ ∙ u : Submodule ℝ R3)ᗮ) (q : ℝ) :
    R3 ≃ᵐ (((ℝ ∙ u : Submodule ℝ R3)ᗮ) × ℝ) :=
  (orthChart u hu).trans (MeasurableEquiv.addRight (-o,-q))

theorem orthShift_fst (u : R3) (hu : ‖u‖=1) (o : (ℝ ∙ u : Submodule ℝ R3)ᗮ) (q : ℝ) (x : R3) :
    (orthShift u hu o q x).1=(ℝ ∙ u : Submodule ℝ R3)ᗮ.orthogonalProjectionOnto x-o := by
  change (orthChart u hu x).1 + -o=_
  rw [chart_fst,sub_eq_add_neg]

theorem orthShift_snd (u : R3) (hu : ‖u‖=1) (o : (ℝ ∙ u : Submodule ℝ R3)ᗮ) (q : ℝ) (x : R3) :
    (orthShift u hu o q x).2=⟪u,x⟫_ℝ-q := by
  change (orthChart u hu x).2 + -q=_
  rw [chart_snd,sub_eq_add_neg]

theorem orthShift_measure (u : R3) (hu : ‖u‖=1) (o : (ℝ ∙ u : Submodule ℝ R3)ᗮ) (q : ℝ) :
    MeasurePreserving (orthShift u hu o q) := by
  let F := (ℝ ∙ u : Submodule ℝ R3)ᗮ
  apply (orthChart_measure u hu).trans
  change MeasurePreserving (fun a : F×ℝ => a+(-o,-q))
    ((volume : Measure F).prod (volume : Measure ℝ)) ((volume : Measure F).prod (volume : Measure ℝ))
  exact measurePreserving_add_right _ _

theorem measEquiv_image_volume {α β : Type*} [MeasureSpace α] [MeasureSpace β] (C : α ≃ᵐ β)
    (hm : MeasurePreserving C) (S : Set α) (hS : MeasurableSet S) :
    volume (C '' S)=volume S := by
  have he : C '' S=C.symm ⁻¹' S := by
    ext z
    change (∃ w∈S,C w=z) ↔ C.symm z∈S
    constructor
    · rintro ⟨w,hw,rfl⟩; simpa using hw
    · intro h; exact ⟨C.symm z,h,C.apply_symm_apply z⟩
  rw [he]
  exact hm.symm.measure_preimage hS.nullMeasurableSet

set_option maxHeartbeats 650000 in
theorem physical_opposite_edge_cap (hTri : PlanarTriangleArea)
    (K : Set R3) (hK : Convex ℝ K) (hKm : IsCompact K) (u : R3) (hu : ‖u‖=1)
    (a b c d x : R3) (q H Δ : ℝ) (hH : 0<H) (hΔ : 0<Δ)
    (ha : a∈K) (hb : b∈K) (hc : c∈K) (hd : d∈K) (hx : x∈K)
    (ha' : ⟪u,a⟫_ℝ=q) (hb' : ⟪u,b⟫_ℝ=q)
    (hc' : ⟪u,c⟫_ℝ=q-H) (hd' : ⟪u,d⟫_ℝ=q-H) (hx' : ⟪u,x⟫_ℝ=q+Δ) :
    ENNReal.ofReal (gramCross (b-a) (d-c)*Δ^2/(6*(H+Δ)))≤
      volume (K∩{y : R3 | q<⟪u,y⟫_ℝ}) := by
  let L : Submodule ℝ R3 := ℝ ∙ u
  let F := Lᗮ
  let o := F.orthogonalProjectionOnto x
  let C := orthShift u hu o q
  let S := C '' K
  let A := F.orthogonalProjectionOnto a-o
  let B := F.orthogonalProjectionOnto b-o
  let P := F.orthogonalProjectionOnto c-o
  let Q := F.orthogonalProjectionOnto d-o
  have hF : Module.finrank ℝ F=2 := by
    have hu' : u ≠ 0 := by intro he; simp [he] at hu
    have HH := L.finrank_add_finrank_orthogonal
    have hL : Module.finrank ℝ L=1 := finrank_span_singleton hu'
    change Module.finrank ℝ L+Module.finrank ℝ F=Module.finrank ℝ R3 at HH
    rw [hL] at HH
    have h3 : Module.finrank ℝ R3=3 := by simp
    omega
  have hY : Convex ℝ ((orthChart u hu) '' K) :=
    hK.linear_image ((chartIso u hu).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (F×ℝ))).toLinearMap
  have hS : Convex ℝ S := by
    have hh : S=(fun v : F×ℝ => (-o,-q)+v) '' ((orthChart u hu) '' K) := by
      change C '' K = _
      rw [image_image]
      have he : (C : R3→(F×ℝ)) = (fun v : F×ℝ => (-o,-q)+v) ∘ orthChart u hu := by
        funext y
        change (orthChart u hu y)+(-o,-q)=(-o,-q)+orthChart u hu y
        exact add_comm _ _
      rw [he]
      rfl
    rw [hh]
    exact hY.translate _
  have hSA : (A,(0:ℝ))∈S := ⟨a,ha,Prod.ext (orthShift_fst u hu o q a) (by dsimp [C]; rw [orthShift_snd,ha',sub_self])⟩
  have hSB : (B,(0:ℝ))∈S := ⟨b,hb,Prod.ext (orthShift_fst u hu o q b) (by dsimp [C]; rw [orthShift_snd,hb',sub_self])⟩
  have hSP : (P,-H)∈S := ⟨c,hc,Prod.ext (orthShift_fst u hu o q c) (by dsimp [C]; rw [orthShift_snd,hc']; ring)⟩
  have hSQ : (Q,-H)∈S := ⟨d,hd,Prod.ext (orthShift_fst u hu o q d) (by dsimp [C]; rw [orthShift_snd,hd']; ring)⟩
  have hSX : ((0:F),Δ)∈S := ⟨x,hx,Prod.ext (by dsimp [C]; rw [orthShift_fst]; exact sub_self _)
    (by dsimp [C]; rw [orthShift_snd,hx']; ring)⟩
  have hO := opposite_edge_cap hF hTri S hS A B P Q H Δ hH hΔ hSA hSB hSP hSQ hSX
  have hAB : B-A=F.orthogonalProjectionOnto (b-a) := by dsimp [A,B]; rw [map_sub]; abel
  have hPQ : Q-P=F.orthogonalProjectionOnto (d-c) := by dsimp [P,Q]; rw [map_sub]; abel
  rw [hAB,hPQ,chart_area_pair_eq u hF (b-a) (d-c)
    (by rw [inner_sub_right,hb',ha',sub_self]) (by rw [inner_sub_right,hd',hc',sub_self])] at hO
  let U := K∩{y : R3 | q<⟪u,y⟫_ℝ}
  have hUm : MeasurableSet U :=
    hKm.measurableSet.inter ((by fun_prop : Continuous (fun y : R3 => ⟪u,y⟫_ℝ)).measurable measurableSet_Ioi)
  have hM : S∩{z : F×ℝ | 0<z.2}=C '' U := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      change 0<(C y).2 at hz
      rw [show (C y).2 = _ from orthShift_snd u hu o q y] at hz
      exact sub_pos.mp hz
    · rintro ⟨y,⟨hy,hqy⟩,rfl⟩
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      change 0<(C y).2
      rw [show (C y).2 = _ from orthShift_snd u hu o q y]
      exact sub_pos.mpr hqy
  rw [hM,measEquiv_image_volume C (orthShift_measure u hu o q) U hUm] at hO
  exact hO

#print axioms physical_opposite_edge_cap
end
end OSP.PalCircumcontact
