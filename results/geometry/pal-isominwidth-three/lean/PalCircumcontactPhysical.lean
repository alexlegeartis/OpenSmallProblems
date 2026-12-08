import PalCircumcontactProjectionFull
import PalCircumcontactFrustum

namespace OSP.PalCircumcontact
open Set MeasureTheory Submodule
open scoped Pointwise InnerProductSpace
local notation "R3" => EuclideanSpace ℝ (Fin 3)
theorem chart_snd (u : R3) (hu : ‖u‖=1) (x : R3) :
    (orthChart u hu x).2=⟪u,x⟫_ℝ := by
  let A : Submodule ℝ R3 := ℝ ∙ u
  let p : A := A.orthogonalProjectionOnto x
  let h : ℝ := (axisToLine u hu).symm p
  change h=_
  have he : (axisToLine u hu) h=p := (axisToLine u hu).apply_symm_apply p
  have hr : (p:R3)=h • u := (congrArg Subtype.val he).symm.trans (axisToLine_coe u hu h)
  let v : A := ⟨u,mem_span_singleton_self u⟩
  have hh := A.inner_orthogonalProjectionOnto_eq_of_mem_left v x
  change ⟪u,(p:R3)⟫_ℝ=⟪u,x⟫_ℝ at hh
  rw [hr,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at hh
  exact hh

theorem orthChart_norm_sq (u : R3) (hu : ‖u‖=1) (x : R3) :
    ‖x‖^2=‖(orthChart u hu x).1‖^2+((orthChart u hu x).2)^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (chartIso u hu x)
  rw [(chartIso u hu).norm_map] at h
  change ‖x‖^2=‖(chartIso u hu x).fst‖^2+((chartIso u hu x).snd)^2
  simpa only [Real.norm_eq_abs,sq_abs] using h

theorem orthChart_ball_section (u : R3) (hu : ‖u‖=1) (r h : ℝ) (hr : 0≤r) (hh : |h|≤r) :
    (fun v : (ℝ ∙ u : Submodule ℝ R3)ᗮ => (v,h)) ⁻¹'
      ((orthChart u hu) '' Metric.closedBall (0:R3) r) =
    Metric.closedBall 0 (Real.sqrt (r^2-h^2)) := by
  let C := orthChart u hu
  ext v
  change (∃ x∈Metric.closedBall (0:R3) r,C x=(v,h)) ↔ v∈Metric.closedBall 0 (Real.sqrt (r^2-h^2))
  have hrh : 0≤r^2-h^2 := by
    have h := (sq_le_sq₀ (abs_nonneg h) hr).2 hh
    rwa [sq_abs,←sub_nonneg] at h
  have hrh' := Real.sq_sqrt hrh
  constructor
  · rintro ⟨x,hx,hx'⟩
    have hnorm := orthChart_norm_sq u hu x
    change ‖x‖^2=‖(C x).1‖^2+(C x).2^2 at hnorm
    rw [hx'] at hnorm
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [hrh']
    have hh := (sq_le_sq₀ (norm_nonneg _) hr).2 hx
    linarith only [hnorm,hh]
  · intro hv
    let x := C.symm (v,h)
    have hx : C x=(v,h) := C.apply_symm_apply _
    refine ⟨x,?_,hx⟩
    have hnorm := orthChart_norm_sq u hu x
    change ‖x‖^2=‖(C x).1‖^2+(C x).2^2 at hnorm
    rw [hx] at hnorm
    rw [Metric.mem_closedBall,dist_zero_right] at hv ⊢
    apply (sq_le_sq₀ (norm_nonneg _) hr).1
    have hh := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hv
    rw [hrh'] at hh
    linarith only [hh,hnorm]


set_option maxHeartbeats 900000 in
theorem physical_frustum_volume (K : Set R3) (hK : Convex ℝ K) (hKm : IsCompact K)
    (u : R3) (hu : ‖u‖=1) (q h r A p : ℝ)
    (hh : q<h) (hr : 0≤r) (hhR : |h|≤r) (hA : 0≤A) (hp : 0≤p)
    (P : Set (ℝ ∙ u : Submodule ℝ R3)ᗮ)
    (hSteiner : ParallelAreaLaw P A p)
    (hbase : ∀ v∈P, (v:R3)+q • u∈K)
    (htop : Metric.closedBall (0:R3) r ∩ {x : R3 | ⟪u,x⟫_ℝ=h} ⊆ K) :
    let b := Real.sqrt (r^2-h^2)
    ENNReal.ofReal ((h-q)/3*(A+p*b/2+Real.pi*b^2)) ≤
      volume (K ∩ {x : R3 | q<⟪u,x⟫_ℝ}) := by
  let L : Submodule ℝ R3 := ℝ ∙ u
  let F := Lᗮ
  let C := orthChart u hu
  let Y := C '' K
  let K' := ((fun w : F×ℝ => w+(0,-q)) '' Y)
  let b := Real.sqrt (r^2-h^2)
  have h0 : Module.finrank ℝ F=2 := by
    have hu' : u ≠ 0 := by intro he; simp [he] at hu
    have H := L.finrank_add_finrank_orthogonal
    have hL : Module.finrank ℝ L=1 := finrank_span_singleton hu'
    change Module.finrank ℝ L+Module.finrank ℝ F=Module.finrank ℝ R3 at H
    rw [hL] at H
    have h3 : Module.finrank ℝ R3=3 := by simp
    omega
  have hYv : Convex ℝ Y := by
    exact hK.linear_image ((chartIso u hu).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (F×ℝ))).toLinearMap
  have hYc : IsCompact Y := hKm.image (by
    change Continuous (fun z : R3 => WithLp.ofLp (chartIso u hu z))
    fun_prop)
  have hKv : Convex ℝ K' := by
    dsimp only [K']
    rw [show (fun w : F×ℝ => w+((0:F),-q)) = (fun w : F×ℝ => ((0:F),-q)+w) from funext fun w => add_comm _ _]
    exact hYv.translate ((0:F),-q)
  have hKc : IsCompact K' := hYc.image (by fun_prop)
  have hB : ∀ v∈P, (v,(0:ℝ))∈K' := by
    intro v hv
    refine ⟨(v,q),?_,by simp⟩
    refine ⟨(v:R3)+q • u,hbase v hv,?_⟩
    apply Prod.ext
    · rw [chart_fst,map_add,map_smul,F.orthogonalProjectionOnto_mem_subspace_eq_self]
      have hn : F.orthogonalProjectionOnto u=0 :=
        L.orthogonalProjectionOnto_orthogonal_apply_eq_zero (mem_span_singleton_self u)
      rw [hn,smul_zero,add_zero]
    · rw [chart_snd,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
      have hO : ⟪u,(v:R3)⟫_ℝ=0 := mem_orthogonal_singleton_iff_inner_right.mp v.property
      rw [hO,zero_add]
  have hT : ∀ v∈Metric.closedBall (0:F) b, (v,h-q)∈K' := by
    intro v hv
    refine ⟨(v,h),?_,by simp [sub_eq_add_neg]⟩
    have he := orthChart_ball_section u hu r h hr hhR
    have hvm : (v,h)∈C '' Metric.closedBall (0:R3) r := by
      change v∈(fun z : F => (z,h)) ⁻¹' (C '' Metric.closedBall (0:R3) r)
      rw [he]
      exact hv
    obtain ⟨x,hx,hCx⟩ := hvm
    exact ⟨x,htop ⟨hx,by
      change ⟪u,x⟫_ℝ=h
      rw [←chart_snd u hu x]
      exact congrArg Prod.snd hCx⟩,hCx⟩
  have onChart := horizontal_frustum_volume h0 K' hKv hKc P (h-q) b A p 0
    (sub_pos.mpr hh) (Real.sqrt_nonneg _) hA hp hSteiner hB hT
  have hEq : K' ∩ {z : F×ℝ | 0<z.2} =
      ((fun w : F×ℝ => w+(0,-q)) '' (C '' (K ∩ {x : R3 | q<⟪u,x⟫_ℝ}))) := by
    ext z
    constructor
    · rintro ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,hz⟩
      refine ⟨C x,⟨x,⟨hx,?_⟩,rfl⟩,rfl⟩
      change 0<(C x).2 + -q at hz
      rw [chart_snd] at hz
      change q<⟪u,x⟫_ℝ
      linarith
    · rintro ⟨_,⟨x,⟨hx,hqx⟩,rfl⟩,rfl⟩
      refine ⟨⟨C x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
      change 0<(C x).2 + -q
      rw [chart_snd]
      change q<⟪u,x⟫_ℝ at hqx
      linarith
  rw [hEq] at onChart
  have hmap : ∀ S : Set (F×ℝ), volume ((fun w : F×ℝ => w+(0,-q)) '' S)=volume S := by
    intro S
    have he : ((fun w : F×ℝ => w+(0,-q)) '' S)=(fun w : F×ℝ => w+(0,q)) ⁻¹' S := by
      ext z
      change (∃ w∈S,w+((0:F),-q)=z) ↔ z+((0:F),q)∈S
      constructor
      · rintro ⟨w,hw,rfl⟩
        have E : w+((0:F),-q)+((0:F),q)=w := by ext <;> simp <;> ring
        rwa [E]
      · intro h; exact ⟨_,h,by ext <;> simp <;> ring⟩
    rw [he]
    change ((volume : Measure F).prod (volume : Measure ℝ)) _ = _
    rw [measure_preimage_add_right]
    rfl
  rw [hmap] at onChart
  let D := K ∩ {x : R3 | q<⟪u,x⟫_ℝ}
  have hDm : MeasurableSet D := hKm.measurableSet.inter ((by fun_prop : Continuous fun x : R3 => ⟪u,x⟫_ℝ).measurable measurableSet_Ioi)
  have hCL : volume (C '' D)=volume D := by
    have he : C '' D = C.symm ⁻¹' D := by
      ext z
      change (∃ w∈D,C w=z) ↔ C.symm z∈D
      constructor
      · rintro ⟨w,hw,rfl⟩; simpa using hw
      · intro h; exact ⟨C.symm z,h,C.apply_symm_apply z⟩
    rw [he]
    exact ((orthChart_measure u hu).symm).measure_preimage hDm.nullMeasurableSet
  rw [hCL] at onChart
  simpa [mul_assoc] using onChart

#print axioms physical_frustum_volume
end OSP.PalCircumcontact
