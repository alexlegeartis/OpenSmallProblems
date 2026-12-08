import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OSP.PalCircumcontact
open Set MeasureTheory
open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def fibers (K : Set (E×ℝ)) (v : E) : Set ℝ := (fun z => (v,z)) ⁻¹' K
def project (K : Set (E×ℝ)) : Set E := Prod.fst '' K

theorem fiber_interval (K : Set (E×ℝ)) (hK : Convex ℝ K)
    (v : E) (d t : ℝ) (hd : 0≤d) (ht : t∈Icc (0:ℝ) 1)
    (h0 : ((0:E),(0:ℝ)) ∈ K) (h1 : ((0:E),d) ∈ K)
    (hv : v∈project K) :
    ∃ z : ℝ, Icc (t*z) (t*z+(1-t)*d) ⊆ fibers K (t • v) := by
  obtain ⟨⟨v',z⟩,hz,hv'⟩ := hv
  change v'=v at hv'
  subst v'
  refine ⟨z,?_⟩
  have hL : (t • v,t*z) ∈ K := by
    have h := hK h0 hz (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
    simpa using h
  have hU : (t • v,t*z+(1-t)*d) ∈ K := by
    have h := hK h1 hz (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
    simpa [mul_comm,add_comm,smul_eq_mul] using h
  intro u hu
  change (t • v,u) ∈ K
  by_cases h : t*z=t*z+(1-t)*d
  · rw [le_antisymm (hu.2.trans_eq h.symm) hu.1]
    exact hL
  · have hp : t*z<t*z+(1-t)*d := lt_of_le_of_ne (hu.1.trans hu.2) h
    let s := (u-t*z)/((1-t)*d)
    have hs : 0<(1-t)*d := by linarith only [hp]
    have hs0 : 0≤s := div_nonneg (sub_nonneg.mpr hu.1) hs.le
    have hs1 : s≤1 := (div_le_iff₀ hs).2 (by linarith only [hu.2])
    have hC := hK hL hU (sub_nonneg.mpr hs1) hs0 (by ring : (1-s)+s=1)
    have he : s*((1-t)*d)=u-t*z := div_mul_cancel₀ _ hs.ne'
    have hf : (1-s) • (t • v) + s • (t • v) = t • v := by rw [←add_smul]; ring_nf; simp
    have hg : (1-s)*(t*z) + s*(t*z+(1-t)*d)=u := by nlinarith only [he]
    simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,hf,hg] using hC

theorem fiber_volume (K : Set (E×ℝ)) (hK : Convex ℝ K)
    (v : E) (d t : ℝ) (hd : 0≤d) (ht : t∈Icc (0:ℝ) 1)
    (h0 : ((0:E),(0:ℝ)) ∈ K) (h1 : ((0:E),d) ∈ K)
    (hv : v∈project K) : ENNReal.ofReal ((1-t)*d) ≤ volume (fibers K (t • v)) := by
  obtain ⟨z,hz⟩ := fiber_interval K hK v d t hd ht h0 h1 hv
  have hh := measure_mono (μ:=volume) hz
  rwa [Real.volume_Icc,show t*z+(1-t)*d-t*z=(1-t)*d by ring] at hh

def projectionRegion {F : Type*} [AddCommGroup F] [Module ℝ F] (P : Set F) (d : ℝ) : Set (F×ℝ) :=
  {y | y.2 ∈ Ioo 0 d ∧ (1-y.2/d)⁻¹ • y.1∈P}

theorem projectionRegion_section {F : Type*} [AddCommGroup F] [Module ℝ F]
    (P : Set F) {d t : ℝ} (hd : 0<d) (ht : t∈Ioo 0 d) :
    (fun x : F => (x,t)) ⁻¹' projectionRegion P d=(fun x : F => (1-t/d) • x) '' P := by
  have h : (1-t/d)≠0 := (sub_pos.mpr ((div_lt_one hd).2 ht.2)).ne'
  ext v
  constructor
  · intro hv
    exact ⟨_,hv.2,by simp only [smul_smul,mul_inv_cancel₀ h,one_smul]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨ht,by simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using hx⟩

theorem projectionVolume_compare {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [SFinite μ]
    (K : Set (F×ℝ)) (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hP : MeasurableSet (project K)) (d : ℝ) (hd : 0<d)
    (h0 : ((0:F),(0:ℝ))∈K) (h1 : ((0:F),d)∈K) :
    (μ.prod volume) (projectionRegion (project K) d) ≤ (μ.prod volume) K := by
  have hm : MeasurableSet (projectionRegion (project K) d) := by
    exact (measurable_snd measurableSet_Ioo).inter
      (hP.preimage (((measurable_const.sub (measurable_snd.div_const d)).inv).smul measurable_fst))
  rw [Measure.prod_apply hm,Measure.prod_apply hKm]
  apply lintegral_mono
  intro v
  change volume (fibers (projectionRegion (project K) d) v) ≤ volume (fibers K v)
  by_cases hfin : volume (fibers K v) = ⊤
  · exact hfin ▸ le_top
  apply le_trans (measure_mono (t:=Icc 0 ((volume (fibers K v)).toReal)) ?_)
  · rw [Real.volume_Icc]
    simpa only [sub_zero] using (ENNReal.ofReal_toReal_le (a:=volume (fibers K v)))
  · intro z hz
    obtain ⟨hzI,hzP⟩ := hz
    have ht : (1-z/d)∈Icc (0:ℝ) 1 := ⟨(sub_pos.mpr ((div_lt_one hd).2 hzI.2)).le,
      sub_le_self _ (div_nonneg hzI.1.le hd.le)⟩
    have htn : (1-z/d)≠0 := (sub_pos.mpr ((div_lt_one hd).2 hzI.2)).ne'
    have hh := fiber_volume K hK ((1-z/d)⁻¹ • v) d (1-z/d) hd.le ht h0 h1 hzP
    have hv : (1-z/d) • ((1-z/d)⁻¹ • v) = v := by rw [smul_smul,mul_inv_cancel₀ htn,one_smul]
    have hzz : (1-(1-z/d))*d=z := by field_simp; ring
    rw [hv,hzz] at hh
    refine ⟨hzI.1.le,?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hh

theorem projectionRegion_measurable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (P : Set F) (hP : MeasurableSet P) (d : ℝ) :
    MeasurableSet (projectionRegion P d) := by
  exact (measurable_snd measurableSet_Ioo).inter
    (hP.preimage (((measurable_const.sub (measurable_snd.div_const d)).inv).smul measurable_fst))

theorem scalar_section_integral (d : ℝ) (hd : 0<d) :
    (∫⁻ t in Ioo (0:ℝ) d, ENNReal.ofReal ((1-t/d)^2))=ENNReal.ofReal (d/3) := by
  have hf : Continuous (fun t : ℝ => (1-t/d)^2) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => (1-t/d)^2) (Ioo 0 d) :=
    (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h_nn : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 d)] (fun t : ℝ => (1-t/d)^2) :=
    Filter.Eventually.of_forall fun t => sq_nonneg _
  rw [←ofReal_integral_eq_lintegral_ofReal hi h_nn]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le hd.le]
  have he : ∀ t : ℝ, (1-t/d)^2 = 1 + (-2/d)*t + (1/d^2)*t^2 := by
    intro t; field_simp; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  · have j := integral_pow (a:=0) (b:=d) (n:=1)
    simp only [pow_one] at j
    rw [j,integral_pow]
    simp
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem projectionRegion_volume {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F=2) (P : Set F) (hP : MeasurableSet P)
    (d : ℝ) (hd : 0<d) :
    ((volume : Measure F).prod (volume : Measure ℝ)) (projectionRegion P d)
      = ENNReal.ofReal (d/3) * volume P := by
  have hm := projectionRegion_measurable P hP d
  rw [Measure.prod_apply_symm hm]
  have he : (fun z : ℝ => (volume : Measure F)
       ((fun v => (v,z)) ⁻¹' projectionRegion P d)) =
       (Ioo (0:ℝ) d).indicator (fun z => ENNReal.ofReal ((1-z/d)^2)*volume P) := by
    ext z
    by_cases hz : z∈Ioo (0:ℝ) d
    · rw [indicator_of_mem hz,projectionRegion_section P hd hz]
      change volume ((1-z/d) • P) = ENNReal.ofReal ((1-z/d)^2) * volume P
      rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume
        (sub_nonneg.mpr ((div_le_iff₀ hd).2 (by simpa using hz.2.le))) P]
      simp [hF]
    · rw [indicator_of_notMem hz]
      have hh : (fun v : F => (v,z)) ⁻¹' projectionRegion P d = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        exact fun _ hh => hz hh.1
      rw [hh,measure_empty]
  change (∫⁻ z : ℝ, (fun z : ℝ => (volume : Measure F)
       ((fun v => (v,z)) ⁻¹' projectionRegion P d)) z) = _
  rw [he,lintegral_indicator measurableSet_Ioo,lintegral_mul_const _ (by fun_prop),scalar_section_integral d hd]

theorem volume_ge_projection_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F=2) (K : Set (F×ℝ)) (hK : Convex ℝ K) (hKm : IsCompact K)
    (d : ℝ) (hd : 0<d) (h0 : ((0:F),(0:ℝ))∈K) (h1 : ((0:F),d)∈K) :
    ENNReal.ofReal (d/3) * volume (project K) ≤ (volume : Measure (F×ℝ)) K := by
  have hp : MeasurableSet (project K) := (hKm.image continuous_fst).measurableSet
  rw [←projectionRegion_volume hF _ hp d hd]
  exact projectionVolume_compare volume K hK hKm.measurableSet hp d hd h0 h1

section Projection3
open scoped InnerProductSpace
open Submodule

local notation "R3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

def axisToLine (u : R3) (hu : ‖u‖=1) :
    ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u : Submodule ℝ R3) := by
  let L : ℝ →ₗᵢ[ℝ] (ℝ ∙ u : Submodule ℝ R3) :=
    { toLinearMap := {
        toFun := fun t => ⟨t • u,smul_mem _ _ (mem_span_singleton_self u)⟩
        map_add' := fun x y => Subtype.ext (add_smul x y u)
        map_smul' := fun c x => Subtype.ext (mul_smul c x u) }
      norm_map' := fun t => by change ‖t • u‖=‖t‖; rw [norm_smul,hu,mul_one] }
  exact LinearIsometryEquiv.ofSurjective L fun ⟨x,hx⟩ => by
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hx
    exact ⟨t,Subtype.ext ht⟩

@[simp] theorem axisToLine_coe (u : R3) (hu : ‖u‖=1) (r : ℝ) :
    ((axisToLine u hu r : (ℝ ∙ u : Submodule ℝ R3)) : R3) = r • u := rfl

def chartIso (u : R3) (hu : ‖u‖=1) :
    R3 ≃ₗᵢ[ℝ] WithLp 2 (((ℝ ∙ u : Submodule ℝ R3)ᗮ) × ℝ) :=
  let A : Submodule ℝ R3 := ℝ ∙ u
  A.orthogonalDecomposition.trans <|
    (LinearIsometryEquiv.withLpProdCongr 2 (axisToLine u hu).symm
      (LinearIsometryEquiv.refl ℝ Aᗮ)).trans
    (LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ Aᗮ)

def orthChart (u : R3) (hu : ‖u‖=1) :
    R3 ≃ᵐ (((ℝ ∙ u : Submodule ℝ R3)ᗮ) × ℝ) :=
  (chartIso u hu).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

theorem orthChart_measure (u : R3) (hu : ‖u‖=1) :
    MeasurePreserving (orthChart u hu) :=
  (chartIso u hu).measurePreserving.trans (WithLp.volume_preserving_ofLp _ _)

@[simp] theorem chart_fst (u : R3) (hu : ‖u‖=1) (x : R3) :
    (orthChart u hu x).1 = (ℝ ∙ u : Submodule ℝ R3)ᗮ.orthogonalProjectionOnto x := by
  simp [orthChart,chartIso]

@[simp] theorem chart_smul (u : R3) (hu : ‖u‖=1) (d : ℝ) :
    orthChart u hu (d • u) = (0,d) := by
  let A : Submodule ℝ R3 := ℝ ∙ u
  have hm : d • u ∈ A := smul_mem _ _ (mem_span_singleton_self u)
  apply Prod.ext
  · rw [chart_fst]
    exact A.orthogonalProjectionOnto_orthogonal_apply_eq_zero hm
  · change (axisToLine u hu).symm (A.orthogonalProjectionOnto (d • u)) = d
    apply (axisToLine u hu).injective
    simp only [LinearIsometryEquiv.apply_symm_apply]
    apply Subtype.ext
    exact congrArg Subtype.val (A.orthogonalProjectionOnto_mem_subspace_eq_self ⟨d • u,hm⟩)

theorem orthogonal_projection_volume3 (K : Set R3) (hKm : IsCompact K) (hK : Convex ℝ K)
    (x y : R3) (hx : x∈K) (hy : y∈K) (u : R3) (hu : ‖u‖=1) (d : ℝ) (hd : 0<d)
    (hxy : y-x=d • u) :
    ENNReal.ofReal (d/3) *
      volume (((ℝ ∙ u : Submodule ℝ R3)ᗮ.orthogonalProjectionOnto) '' K) ≤ volume K := by
  let A : Submodule ℝ R3 := ℝ ∙ u
  let F := Aᗮ
  let L := (fun z : R3 => z-x) '' K
  let C := orthChart u hu
  have hLc : IsCompact L := hKm.image (by fun_prop)
  have hLv : Convex ℝ L := by
    dsimp [L]
    simpa only [sub_eq_add_neg,add_comm] using hK.translate (-x)
  have hLvol : volume L=volume K := by
    have hEq : L = (fun z : R3 => z+x) ⁻¹' K := by ext z; simp [L,sub_eq_iff_eq_add]
    rw [hEq,measure_preimage_add_right]
  have hzero : (0 : R3)∈L := ⟨x,hx,sub_self x⟩
  have hdu : d • u∈L := ⟨y,hy,hxy⟩
  have hFdim : Module.finrank ℝ F=2 := by
    have hu' : u ≠ 0 := by intro he; simp [he] at hu
    have hh := A.finrank_add_finrank_orthogonal
    have ha : Module.finrank ℝ A=1 := finrank_span_singleton hu'
    change Module.finrank ℝ A+Module.finrank ℝ F=Module.finrank ℝ R3 at hh
    rw [ha] at hh
    have hs : Module.finrank ℝ R3=3 := by simp
    omega
  have hC : Convex ℝ (C '' L) := by
    exact hLv.linear_image ((chartIso u hu).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (F×ℝ))).toLinearMap
  have hCc : IsCompact (C '' L) := hLc.image (by
    change Continuous (fun z : R3 => WithLp.ofLp (chartIso u hu z)); fun_prop)
  have hCL : volume (C '' L) = volume L := by
    have he : C '' L = C.symm ⁻¹' L := by
      ext z
      change (∃ w∈L,C w=z) ↔ C.symm z∈L
      constructor
      · rintro ⟨w,hw,rfl⟩; simpa using hw
      · intro h; exact ⟨C.symm z,h,C.apply_symm_apply z⟩
    rw [he]
    exact ((orthChart_measure u hu).symm).measure_preimage hLc.measurableSet.nullMeasurableSet
  have hbot : ((0:F),0)∈C '' L := ⟨0,hzero,by simpa using chart_smul u hu 0⟩
  have htop : ((0:F),d)∈C '' L := ⟨d • u,hdu,chart_smul u hu d⟩
  have hv := volume_ge_projection_mul hFdim _ hC hCc d hd hbot htop
  rw [hCL,hLvol] at hv
  have hp : project (C '' L) = (fun z : F => z + F.orthogonalProjectionOnto x) ⁻¹'
      (F.orthogonalProjectionOnto '' K) := by
    rw [project,image_image]
    ext z
    change (∃ a∈L,(C a).1=z) ↔ _
    simp only [C,chart_fst,L,mem_image,mem_preimage]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,hEq⟩
      exact ⟨a,ha,sub_eq_iff_eq_add.mp (by simpa only [map_sub] using hEq)⟩
    · rintro ⟨a,ha,hEq⟩
      exact ⟨a-x,⟨a,ha,rfl⟩,by simpa only [map_sub] using sub_eq_iff_eq_add.mpr hEq⟩
  rw [hp,measure_preimage_add_right] at hv
  exact hv

def PlanarPal1921 : Prop :=
  ∀ (U : Submodule ℝ R3), Module.finrank ℝ U=2 →
  ∀ P : Set U, IsCompact P → Convex ℝ P →
    (∀ u : U, ‖u‖=1 → ∃ x∈P, ∃ y∈P, (1:ℝ)≤⟪u,x-y⟫_ℝ) →
    ENNReal.ofReal (1/Real.sqrt 3) ≤ volume P

theorem diameter_bound_from_planarPal (hPal : PlanarPal1921)
    (K : Set R3) (hKm : IsCompact K) (hK : Convex ℝ K)
    (hW : ∀ u : R3, ‖u‖=1 → ∃ x∈K, ∃ y∈K, (1:ℝ)≤⟪u,x-y⟫_ℝ)
    (x y : R3) (hx : x ∈ K) (hy : y ∈ K) :
    ‖y-x‖ ≤ 3 * Real.sqrt 3 * (volume K).toReal := by
  let d := ‖y-x‖
  by_cases hd : 0<d
  · let u := d⁻¹ • (y-x)
    have hu : ‖u‖=1 := by
      change ‖d⁻¹ • (y-x)‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le)]
      change d⁻¹*d=1
      exact inv_mul_cancel₀ hd.ne'
    have hxy : y-x=d • u := by simp only [u,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    let A : Submodule ℝ R3 := ℝ ∙ u
    let F := Aᗮ
    have hFdim : Module.finrank ℝ F=2 := by
      have hu' : u ≠ 0 := by intro he; simp [he] at hu
      have hh := A.finrank_add_finrank_orthogonal
      have ha : Module.finrank ℝ A=1 := finrank_span_singleton hu'
      change Module.finrank ℝ A+Module.finrank ℝ F=Module.finrank ℝ R3 at hh
      rw [ha] at hh
      have hs : Module.finrank ℝ R3=3 := by simp
      omega
    let P := F.orthogonalProjectionOnto '' K
    have hPc : IsCompact P := hKm.image F.orthogonalProjectionOnto.continuous
    have hPv : Convex ℝ P := hK.linear_image F.orthogonalProjectionOnto.toLinearMap
    have hPw (v : F) (hv : ‖v‖=1) : ∃ a∈P, ∃ b∈P, (1:ℝ)≤⟪v,a-b⟫_ℝ := by
      obtain ⟨a,ha,b,hb,hh⟩ := hW (v : R3) hv
      refine ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,?_⟩
      rw [←map_sub]
      exact (F.inner_orthogonalProjectionOnto_eq_of_mem_left v (a-b)).symm ▸ hh
    have hpa := hPal F hFdim P hPc hPv hPw
    have hvol := orthogonal_projection_volume3 K hKm hK x y hx hy u hu d hd hxy
    change ENNReal.ofReal (d/3)*volume P≤volume K at hvol
    have hc : ENNReal.ofReal (d/3*(1/Real.sqrt 3))≤volume K := by
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤d/3)]
      exact (mul_le_mul' le_rfl hpa).trans hvol
    have hh := (ENNReal.ofReal_le_iff_le_toReal hKm.measure_ne_top).1 hc
    have hp : 0<Real.sqrt (3:ℝ) := by positivity
    have hh' := (div_le_iff₀ hp).1 (show (d/3)/Real.sqrt 3≤(volume K).toReal by simpa [div_eq_mul_inv] using hh)
    change d≤_
    linarith only [hh']
  · change d≤_
    linarith only [le_of_not_gt hd,show 0≤3*Real.sqrt 3*(volume K).toReal by positivity]

end
end Projection3

#print axioms diameter_bound_from_planarPal
#print axioms orthogonal_projection_volume3
#print axioms chart_smul
#print axioms orthChart_measure
#print axioms volume_ge_projection_mul
#print axioms projectionRegion_volume
#print axioms scalar_section_integral
#print axioms fiber_volume
#print axioms projectionVolume_compare
end OSP.PalCircumcontact
