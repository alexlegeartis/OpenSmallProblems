import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeeNoelScale
namespace OSP.LeeNoel
noncomputable section
open Set MeasureTheory
open scoped ENNReal

def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)
noncomputable instance : IsProbabilityMeasure unitMeasure where
  measure_univ := by simp [unitMeasure, Real.volume_Icc]

@[ext] structure Graphon where
  w : ℝ × ℝ → ℝ
  measurable : Measurable w
  symmetric : ∀ x y, w (x,y) = w (y,x)
  bounds : ∀ x, w x ∈ Icc 0 1

abbrev Triple := ℝ × (ℝ × ℝ)
def cubeMeasure : Measure Triple := unitMeasure.prod (unitMeasure.prod unitMeasure)
noncomputable instance : IsProbabilityMeasure cubeMeasure := by
  unfold cubeMeasure
  infer_instance

def edge0 (W : Graphon) (z : Triple) : ℝ := W.w (z.1,z.2.1)
def edge1 (W : Graphon) (z : Triple) : ℝ := W.w (z.2.1,z.2.2)
def edge2 (W : Graphon) (z : Triple) : ℝ := W.w (z.2.2,z.1)

def e (W : Graphon) : ℝ := ∫ z, edge0 W z ∂cubeMeasure
def cherry (W : Graphon) : ℝ := ∫ z, edge0 W z * edge1 W z ∂cubeMeasure
def tri (W : Graphon) : ℝ := ∫ z, edge0 W z * edge1 W z * edge2 W z ∂cubeMeasure

def complement (W : Graphon) : Graphon :=
  ⟨fun x => 1-W.w x,measurable_const.sub W.measurable,
    fun x y => by rw [W.symmetric], fun x => ⟨sub_nonneg.mpr (W.bounds x).2,sub_le_self _ (W.bounds x).1⟩⟩

def rescale (W : Graphon) (v : ℝ) (hv : v ∈ Icc 0 1) : Graphon :=
  ⟨fun x => (1-v)*W.w x, measurable_const.mul W.measurable,
    fun x y => by rw [W.symmetric], fun x => ⟨mul_nonneg (sub_nonneg.mpr hv.2) (W.bounds x).1,
      (mul_le_of_le_one_left (W.bounds x).1 (sub_le_self _ hv.1)).trans (W.bounds x).2⟩⟩

def profile (W : Graphon) : Profile := ⟨2*e W-1,tri W,tri (complement W)⟩

def rotate : Triple ≃ᵐ Triple :=
  (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ Triple).symm.trans
    (MeasurableEquiv.prodComm : (ℝ × ℝ) × ℝ ≃ᵐ Triple)

theorem rotate_apply (z : Triple) : rotate z = (z.2.2,z.1,z.2.1) := rfl

theorem rotate_measurePreserving : MeasurePreserving rotate cubeMeasure cubeMeasure :=
  (Measure.measurePreserving_swap (μ := unitMeasure.prod unitMeasure) (ν := unitMeasure)).comp
    (measurePreserving_prodAssoc unitMeasure unitMeasure unitMeasure).symm

theorem integral_rotate (f : Triple → ℝ) :
    (∫ z, f (rotate z) ∂cubeMeasure) = ∫ z, f z ∂cubeMeasure :=
  rotate_measurePreserving.integral_comp' f

theorem edge_same (W : Graphon) :
    (∫ z, edge1 W z ∂cubeMeasure) = e W ∧ (∫ z, edge2 W z ∂cubeMeasure) = e W := by
  constructor
  · simpa only [rotate_apply,e,edge0,edge1] using (integral_rotate (edge1 W)).symm
  · simpa only [rotate_apply,e,edge0,edge2] using integral_rotate (edge0 W)

theorem cherry_same (W : Graphon) :
    (∫ z, edge1 W z * edge2 W z ∂cubeMeasure) = cherry W ∧
    (∫ z, edge2 W z * edge0 W z ∂cubeMeasure) = cherry W := by
  constructor
  · simpa only [rotate_apply,cherry,edge0,edge1,edge2] using (integral_rotate (fun z => edge1 W z * edge2 W z)).symm
  · simpa only [rotate_apply,cherry,edge0,edge1,edge2] using integral_rotate (fun z => edge0 W z * edge1 W z)

theorem integrable_bounded {f : Triple → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ M) : Integrable f cubeMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hb)

theorem edge0_meas (W : Graphon) : Measurable (edge0 W) :=
  W.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
theorem edge1_meas (W : Graphon) : Measurable (edge1 W) :=
  W.measurable.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
theorem edge2_meas (W : Graphon) : Measurable (edge2 W) :=
  W.measurable.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)

theorem edge0_bounds (W : Graphon) (z : Triple) : edge0 W z ∈ Icc 0 1 := W.bounds _
theorem edge0_int (W : Graphon) : Integrable (edge0 W) cubeMeasure :=
  integrable_bounded (edge0_meas W) (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (edge0_bounds W z).1]; exact (edge0_bounds W z).2)
theorem edge1_bounds (W : Graphon) (z : Triple) : edge1 W z ∈ Icc 0 1 := W.bounds _
theorem edge1_int (W : Graphon) : Integrable (edge1 W) cubeMeasure :=
  integrable_bounded (edge1_meas W) (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (edge1_bounds W z).1]; exact (edge1_bounds W z).2)
theorem edge2_bounds (W : Graphon) (z : Triple) : edge2 W z ∈ Icc 0 1 := W.bounds _
theorem edge2_int (W : Graphon) : Integrable (edge2 W) cubeMeasure :=
  integrable_bounded (edge2_meas W) (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (edge2_bounds W z).1]; exact (edge2_bounds W z).2)
theorem cherry_int01 (W : Graphon) : Integrable (fun z => edge0 W z*edge1 W z) cubeMeasure :=
   integrable_bounded ((edge0_meas W).mul (edge1_meas W)) (fun z => by
     rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (edge0_bounds W z).1,abs_of_nonneg (edge1_bounds W z).1]
     exact mul_le_one₀ (edge0_bounds W z).2 (edge1_bounds W z).1 (edge1_bounds W z).2)
theorem cherry_int12 (W : Graphon) : Integrable (fun z => edge1 W z*edge2 W z) cubeMeasure :=
   integrable_bounded ((edge1_meas W).mul (edge2_meas W)) (fun z => by
     rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (edge1_bounds W z).1,abs_of_nonneg (edge2_bounds W z).1]
     exact mul_le_one₀ (edge1_bounds W z).2 (edge2_bounds W z).1 (edge2_bounds W z).2)
theorem cherry_int20 (W : Graphon) : Integrable (fun z => edge2 W z*edge0 W z) cubeMeasure :=
   integrable_bounded ((edge2_meas W).mul (edge0_meas W)) (fun z => by
     rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (edge2_bounds W z).1,abs_of_nonneg (edge0_bounds W z).1]
     exact mul_le_one₀ (edge2_bounds W z).2 (edge0_bounds W z).1 (edge0_bounds W z).2)
theorem tri_int (W : Graphon) : Integrable (fun z => edge0 W z*edge1 W z*edge2 W z) cubeMeasure :=
   integrable_bounded (((edge0_meas W).mul (edge1_meas W)).mul (edge2_meas W)) (fun z => by
     rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (edge0_bounds W z).1,abs_of_nonneg (edge1_bounds W z).1,abs_of_nonneg (edge2_bounds W z).1]
     exact mul_le_one₀ (mul_le_one₀ (edge0_bounds W z).2 (edge1_bounds W z).1 (edge1_bounds W z).2)
      (edge2_bounds W z).1 (edge2_bounds W z).2)

theorem edge_density_bounds (W : Graphon) : e W ∈ Icc 0 1 := by
  constructor
  · exact integral_nonneg fun z => (edge0_bounds W z).1
  · have h := integral_mono (edge0_int W) (integrable_const (1:ℝ)) (fun z => (edge0_bounds W z).2)
    simpa [e] using h

theorem triangle_bounds (W : Graphon) : tri W ∈ Icc 0 1 := by
  constructor
  · exact integral_nonneg fun z => mul_nonneg (mul_nonneg (edge0_bounds W z).1 (edge1_bounds W z).1) (edge2_bounds W z).1
  · have h := integral_mono (tri_int W) (integrable_const (1:ℝ)) fun z =>
      mul_le_one₀ (mul_le_one₀ (edge0_bounds W z).2 (edge1_bounds W z).1 (edge1_bounds W z).2)
          (edge2_bounds W z).1 (edge2_bounds W z).2
    simpa [tri] using h

theorem e_complement (W : Graphon) : e (complement W) = 1-e W := by
  unfold e
  change ∫ z, 1-edge0 W z ∂cubeMeasure = _
  rw [integral_sub (integrable_const _) (edge0_int W)]
  simp

private theorem iAdd {f g : Triple → ℝ} (hf : Integrable f cubeMeasure) (hg : Integrable g cubeMeasure) :
    (∫ z, f z+g z ∂cubeMeasure) = (∫ z, f z ∂cubeMeasure)+(∫ z, g z ∂cubeMeasure) :=
  integral_add hf hg

private theorem iSub {f g : Triple → ℝ} (hf : Integrable f cubeMeasure) (hg : Integrable g cubeMeasure) :
    (∫ z, f z-g z ∂cubeMeasure) = (∫ z, f z ∂cubeMeasure)-(∫ z, g z ∂cubeMeasure) :=
  integral_sub hf hg

theorem cherry_complement (W : Graphon) : cherry (complement W) = 1-2*e W+cherry W := by
  unfold cherry
  have h (z : Triple) : edge0 (complement W) z * edge1 (complement W) z =
      ((1-edge0 W z)-edge1 W z)+edge0 W z*edge1 W z := by unfold edge0 edge1 complement; ring
  simp_rw [h]
  have H0 := iAdd (((integrable_const (μ := cubeMeasure) (1:ℝ)).sub (edge0_int W)).sub (edge1_int W)) (cherry_int01 W)
  have H1 := iSub ((integrable_const (μ := cubeMeasure) (1:ℝ)).sub (edge0_int W)) (edge1_int W)
  have H2 := iSub (integrable_const (μ := cubeMeasure) (1:ℝ)) (edge0_int W)
  have H3 := (edge_same W).1
  simp only [Pi.add_apply,Pi.sub_apply] at H0 H1 H2 H3
  rw [H0,H1,H2,H3]
  simp only [integral_const, probReal_univ, one_smul, e]
  ring

theorem triangle_complement (W : Graphon) :
    tri (complement W) = 1-3*e W+3*cherry W-tri W := by
  have hp (z : Triple) : edge0 (complement W) z * edge1 (complement W) z * edge2 (complement W) z =
    ((((((1-edge0 W z)-edge1 W z)-edge2 W z)+edge0 W z*edge1 W z)+
       edge1 W z*edge2 W z)+edge2 W z*edge0 W z)-edge0 W z*edge1 W z*edge2 W z := by
       unfold edge0 edge1 edge2 complement
       ring
  unfold tri
  simp_rw [hp]
  have hi0 := ((integrable_const (μ := cubeMeasure) (1:ℝ)).sub (edge0_int W)).sub (edge1_int W) |>.sub (edge2_int W)
  have H0 := iSub (((hi0.add (cherry_int01 W)).add (cherry_int12 W)).add (cherry_int20 W)) (tri_int W)
  have H1 := iAdd ((hi0.add (cherry_int01 W)).add (cherry_int12 W)) (cherry_int20 W)
  have H2 := iAdd (hi0.add (cherry_int01 W)) (cherry_int12 W)
  have H3 := iAdd hi0 (cherry_int01 W)
  have H4 := iSub (((integrable_const (μ := cubeMeasure) (1:ℝ)).sub (edge0_int W)).sub (edge1_int W)) (edge2_int W)
  have H5 := iSub ((integrable_const (μ := cubeMeasure) (1:ℝ)).sub (edge0_int W)) (edge1_int W)
  have H6 := iSub (integrable_const (μ := cubeMeasure) (1:ℝ)) (edge0_int W)
  have H7 := (edge_same W).1
  have H8 := (edge_same W).2
  have H9 := (cherry_same W).1
  have H10 := (cherry_same W).2
  simp only [Pi.add_apply,Pi.sub_apply] at H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  rw [H0,H1,H2,H3,H4,H5,H6,H7,H8,H9,H10]
  simp only [integral_const, probReal_univ, one_smul, e, cherry]
  ring

theorem e_rescale (W : Graphon) {v : ℝ} (hv : v ∈ Icc 0 1) :
    e (rescale W v hv) = (1-v)*e W := by
  unfold e
  change (∫ z, (1-v)*edge0 W z ∂cubeMeasure) = _
  exact integral_const_mul _ _

theorem tri_affine (W : Graphon) (c v : ℝ) :
    (∫ z, (c*edge0 W z+v)*(c*edge1 W z+v)*(c*edge2 W z+v) ∂cubeMeasure) =
      c^3*tri W+3*v*c^2*cherry W+3*v^2*c*e W+v^3 := by
  let f0 (z : Triple) := c^3*(edge0 W z*edge1 W z*edge2 W z)
  let f1 (z : Triple) := (v*c^2)*(edge0 W z*edge1 W z)
  let f2 (z : Triple) := (v*c^2)*(edge1 W z*edge2 W z)
  let f3 (z : Triple) := (v*c^2)*(edge2 W z*edge0 W z)
  let f4 (z : Triple) := (v^2*c)*edge0 W z
  let f5 (z : Triple) := (v^2*c)*edge1 W z
  let f6 (z : Triple) := (v^2*c)*edge2 W z
  let f7 (_ : Triple) := v^3
  have hp (z : Triple) : (c*edge0 W z+v)*(c*edge1 W z+v)*(c*edge2 W z+v) =
    ((((((f0 z+f1 z)+f2 z)+f3 z)+f4 z)+f5 z)+f6 z)+f7 z := by
      dsimp [f0,f1,f2,f3,f4,f5,f6,f7]
      ring
  have h0 : Integrable f0 cubeMeasure := (tri_int W).const_mul _
  have h1 : Integrable f1 cubeMeasure := (cherry_int01 W).const_mul _
  have h2 : Integrable f2 cubeMeasure := (cherry_int12 W).const_mul _
  have h3 : Integrable f3 cubeMeasure := (cherry_int20 W).const_mul _
  have h4 : Integrable f4 cubeMeasure := (edge0_int W).const_mul _
  have h5 : Integrable f5 cubeMeasure := (edge1_int W).const_mul _
  have h6 : Integrable f6 cubeMeasure := (edge2_int W).const_mul _
  have h7 : Integrable f7 cubeMeasure := integrable_const _
  simp_rw [hp]
  have H0 := iAdd ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6) h7
  have H1 := iAdd (((((h0.add h1).add h2).add h3).add h4).add h5) h6
  have H2 := iAdd ((((h0.add h1).add h2).add h3).add h4) h5
  have H3 := iAdd (((h0.add h1).add h2).add h3) h4
  have H4 := iAdd ((h0.add h1).add h2) h3
  have H5 := iAdd (h0.add h1) h2
  have H6 := iAdd h0 h1
  simp only [Pi.add_apply,Pi.sub_apply] at H0 H1 H2 H3 H4 H5 H6
  rw [H0,H1,H2,H3,H4,H5,H6]
  simp only [f0,f1,f2,f3,f4,f5,f6,f7,integral_const_mul,integral_const,
    probReal_univ,one_smul,(cherry_same W).1,(cherry_same W).2,
    (edge_same W).1,(edge_same W).2,tri,cherry,e]
  ring

theorem tri_rescale (W : Graphon) {v : ℝ} (hv : v ∈ Icc 0 1) :
    tri (rescale W v hv) = (1-v)^3*tri W := by
  simpa [tri,edge0,edge1,edge2,rescale] using tri_affine W (1-v) 0

theorem double_complement (W : Graphon) : complement (complement W) = W := by
  ext z
  change 1-(1-W.w z) = W.w z
  ring

theorem profile_complement (W : Graphon) :
    profile (complement W) = ⟨-(profile W).x,(profile W).b,(profile W).a⟩ := by
  simp only [profile, double_complement, e_complement]
  congr 1
  ring

theorem profile_rescale (W : Graphon) {v : ℝ} (hv : v ∈ Icc 0 1) :
    profile (rescale W v hv) = scale (profile W) v := by
  have hB : tri (complement (rescale W v hv)) =
      (1-v)^3*tri (complement W)+3*v*(1-v)^2*cherry (complement W)+
        3*v^2*(1-v)*e (complement W)+v^3 := by
    unfold tri at ⊢
    convert! tri_affine (complement W) (1-v) v using 2 <;>
      simp only [edge0,edge1,edge2,complement,rescale] <;> ring
  have hCherry : 3*cherry (complement W) = tri W+tri (complement W)+2-3*e W := by
    rw [cherry_complement, triangle_complement]
    ring
  have he : p (profile W) = e W := by unfold p profile; ring
  simp only [profile, scale, scaleX, scaleA, scaleB, e_rescale W hv, tri_rescale W hv]
  congr 1
  · ring
  · rw [hB,e_complement]
    have hP : (1+(2*e W-1))/2 = e W := by ring
    simp only [p] at he
    rw [show p ⟨2*e W-1,tri W,tri (complement W)⟩ = e W from he]
    nlinarith only [congrArg (fun t => v*(1-v)^2*t) hCherry]

def degree (W : Graphon) (x : ℝ) : ℝ := ∫ y, W.w (x,y) ∂unitMeasure

theorem e_degree (W : Graphon) : e W = ∫ x, degree W x ∂unitMeasure := by
  unfold e cubeMeasure
  rw [integral_prod _ (edge0_int W)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (∫ yz, W.w (x,yz.1) ∂unitMeasure.prod unitMeasure) = _
    have ht := integral_prod_mul (μ := unitMeasure) (ν := unitMeasure) (fun y => W.w (x,y)) (fun _ => (1:ℝ))
    simpa [degree] using ht

theorem cherry_degree (W : Graphon) : cherry W = ∫ x, degree W x^2 ∂unitMeasure := by
  rw [← (cherry_same W).2]
  rw [show cubeMeasure = unitMeasure.prod (unitMeasure.prod unitMeasure) from rfl,
    integral_prod _ (cherry_int20 W)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [edge0,edge2]
    simp_rw [W.symmetric _ x]
    simp_rw [mul_comm (W.w (x,_)) (W.w (x,_))]
    change (∫ yz, W.w (x,yz.1)*W.w (x,yz.2) ∂unitMeasure.prod unitMeasure) = _
    simpa only [degree,pow_two] using (integral_prod_mul (μ := unitMeasure) (ν := unitMeasure)
      (fun y => W.w (x,y)) (fun y => W.w (x,y)))

theorem e_sq_le_cherry (W : Graphon) : (e W)^2 ≤ cherry W := by
  have hi0 : Integrable (edge0 W) (unitMeasure.prod (unitMeasure.prod unitMeasure)) := edge0_int W
  have h0 := hi0.integral_prod_left
  have hd : Integrable (degree W) unitMeasure := by
    change Integrable (fun x => ∫ yz, W.w (x,yz.1) ∂unitMeasure.prod unitMeasure) unitMeasure at h0
    convert h0 using 1
    funext x
    have ht := integral_prod_mul (μ := unitMeasure) (ν := unitMeasure) (fun y => W.w (x,y)) (fun _ => (1:ℝ))
    simpa [degree] using ht.symm
  have hi1 : Integrable (fun z => edge2 W z*edge0 W z) (unitMeasure.prod (unitMeasure.prod unitMeasure)) := cherry_int20 W
  have h1 := hi1.integral_prod_left
  have hs : Integrable (fun x => degree W x ^ 2) unitMeasure := by
    change Integrable (fun x => ∫ yz, W.w (yz.2,x)*W.w (x,yz.1) ∂unitMeasure.prod unitMeasure) unitMeasure at h1
    convert h1 using 1
    funext x
    simp_rw [W.symmetric _ x, mul_comm (W.w (x,_)) (W.w (x,_))]
    simpa only [degree,pow_two] using (integral_prod_mul (μ := unitMeasure) (ν := unitMeasure)
      (fun y => W.w (x,y)) (fun y => W.w (x,y))).symm
  have hk : 0 ≤ ∫ x, (degree W x-e W)^2 ∂unitMeasure := integral_nonneg (fun x => sq_nonneg _)
  have hh (x : ℝ) : (degree W x-e W)^2 =
      (degree W x^2-(2*e W)*degree W x)+(e W)^2 := by ring
  simp_rw [hh] at hk
  have hAdd := integral_add (hs.sub (hd.const_mul (2*e W))) (integrable_const (μ := unitMeasure) ((e W)^2))
  have hSub := integral_sub hs (hd.const_mul (2*e W))
  simp only [Pi.add_apply,Pi.sub_apply] at hAdd hSub
  rw [hAdd,hSub,integral_const_mul,← cherry_degree,← e_degree] at hk
  simp only [integral_const, probReal_univ, one_smul] at hk
  nlinarith

theorem high_triangle (W : Graphon) : 2*(e W)^2-e W ≤ tri W := by
  have hbound (z : Triple) :
      edge0 W z*edge1 W z+edge2 W z*edge0 W z-edge0 W z ≤
        edge0 W z*edge1 W z*edge2 W z := by
    have h := mul_nonneg (edge0_bounds W z).1
      (mul_nonneg (sub_nonneg.mpr (edge1_bounds W z).2) (sub_nonneg.mpr (edge2_bounds W z).2))
    linarith only [show edge0 W z * ((1-edge1 W z)*(1-edge2 W z)) =
      edge0 W z*edge1 W z*edge2 W z-(edge0 W z*edge1 W z+edge2 W z*edge0 W z-edge0 W z) by ring,h]
  have hi : Integrable (fun z => edge0 W z*edge1 W z+edge2 W z*edge0 W z-edge0 W z) cubeMeasure :=
    ((cherry_int01 W).add (cherry_int20 W)).sub (edge0_int W)
  have hh := integral_mono hi (tri_int W) hbound
  have hSub := iSub ((cherry_int01 W).add (cherry_int20 W)) (edge0_int W)
  simp only [Pi.add_apply] at hSub
  rw [hSub,iAdd (cherry_int01 W) (cherry_int20 W),(cherry_same W).2] at hh
  change cherry W+cherry W-e W ≤ tri W at hh
  linarith [e_sq_le_cherry W]

theorem goodman (W : Graphon) :
    2+6*(profile W).x^2 ≤ A (profile W)+B (profile W) := by
  unfold A B profile
  dsimp
  rw [triangle_complement]
  nlinarith only [e_sq_le_cherry W]

#print axioms goodman
#print axioms high_triangle
#print axioms profile_rescale
#print axioms triangle_complement
#print axioms rotate_measurePreserving
#print axioms tri_int
end
end OSP.LeeNoel
