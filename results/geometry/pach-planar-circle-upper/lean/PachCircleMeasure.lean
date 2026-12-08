import PachStrict
import Mathlib.MeasureTheory.Group.AddCircle
namespace OSP.Pach
open Real Set Metric MeasureTheory
open scoped ENNReal
noncomputable section

abbrev AngCircle := AddCircle (2*π)
local instance period_pos : Fact (0<2*π) := ⟨by positivity⟩

def circleSite : AngCircle → Plane :=
  Function.Periodic.lift (show Function.Periodic circlePoint (2*π) from circlePoint_period)

@[simp] lemma circleSite_coe (t : ℝ) : circleSite (t : AngCircle) = circlePoint t := by
  exact Function.Periodic.lift_coe _ _

lemma circleSite_unit (x : AngCircle) : unitSite (circleSite x) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact circlePoint_unit _

lemma circleSite_injective : Function.Injective circleSite := by
  intro a b he
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective b
  change circleSite (x:AngCircle)=circleSite (y:AngCircle) at he
  rw [circleSite_coe,circleSite_coe] at he
  have h₁ : cos x=cos y := congrArg Prod.fst he
  have h₂ : sin x=sin y := congrArg Prod.snd he
  have hc : cos (x-y)=1 := by rw [cos_sub,h₁,h₂]; nlinarith [cos_sq_add_sin_sq y]
  obtain ⟨n,hn⟩ := (cos_eq_one_iff (x-y)).mp hc
  have hx : x=y+(n:ℝ)*(2*π) := by linarith
  change (x:AngCircle)=(y:AngCircle)
  rw [hx,AddCircle.coe_add,←zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,add_zero]

lemma arc_ball_radius (t y : ℝ) (hy : y∈Icc t (t+π/3)) :
    (y : AngCircle) ∈ closedBall ((t+π/6:ℝ) : AngCircle) (π/6) := by
  have hb : |y-(t+π/6)|≤π/6 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [mem_closedBall,dist_eq_norm,←AddCircle.coe_sub]
  rw [(AddCircle.norm_coe_eq_abs_iff (p := 2*π) (by positivity)).mpr
       (by rw [abs_of_pos (show 0<2*π by positivity)]; linarith [pi_pos])]
  exact hb

lemma short_arc_circle_ball {S : Finset AngCircle}
    (h : ShortArc (↑(S.image circleSite) : Set Plane)) :
    ∃ center : AngCircle, ∀ q∈S, q∈closedBall center (π/6) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨((t+π/6:ℝ):AngCircle),?_⟩
  intro q hq
  obtain ⟨u,hu,hp⟩ := ht (Finset.mem_image_of_mem _ hq)
  have he : (u:AngCircle)=q := circleSite_injective (by rw [circleSite_coe,hp])
  simpa only [he] using arc_ball_radius t u hu

lemma ball_measure (c : AngCircle) : volume (closedBall c (π/6)) = ENNReal.ofReal (π/3) := by
  rw [AddCircle.volume_closedBall, min_eq_right (by linarith [pi_pos]), show 2*(π/6)=π/3 by ring]

lemma not_ball_finite (S : Set AngCircle) (hS : ENNReal.ofReal (π/3)<volume S) :
    ∃ F : Finset AngCircle, (↑F : Set AngCircle) ⊆ S ∧
      ¬ ∃ c : AngCircle, ∀ z∈F, z∈closedBall c (π/6) := by
  classical
  by_contra! h
  have he : (⋂ x : S, closedBall x.1 (π/6)).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun _ => isClosed_closedBall)
    intro K
    let F := K.image (Subtype.val : S → AngCircle)
    have hF : (↑F : Set AngCircle) ⊆ S := by
      intro x hx
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
      exact w.2
    obtain ⟨c,hc⟩ := h F hF
    refine ⟨c,?_⟩
    simp only [mem_iInter]
    intro z hz
    simpa only [mem_closedBall,dist_comm c z.1] using hc z.1 (Finset.mem_image_of_mem _ hz)
  obtain ⟨c,hc⟩ := he
  have hsub : S⊆closedBall c (π/6) := by
    intro x hx
    have hm := mem_iInter.mp hc ⟨x,hx⟩
    simpa only [mem_closedBall,dist_comm x c] using hm
  have hm := measure_mono (μ := (volume : Measure AngCircle)) hsub
  rw [ball_measure] at hm
  exact (not_lt_of_ge hm) hS

lemma open_ball_measure (c : AngCircle) : volume (ball c (π/6)) = ENNReal.ofReal (π/3) := by
  rw [←measure_congr (AddCircle.closedBall_ae_eq_ball (x := c) (ε := π/6)), ball_measure]

lemma open_ball_repr {t : ℝ} {z : AngCircle} (hz : z∈ball (t:AngCircle) (π/6)) :
    ∃ s : ℝ, (s:AngCircle)=z ∧ |s-t|<π/6 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
  let r := dist (y:AngCircle) (t:AngCircle)
  have hr : r<π/6 := hz
  have hy : y ∈ ((↑) : ℝ→AngCircle) ⁻¹' closedBall (t:AngCircle) r := by change dist (y:AngCircle) (t:AngCircle) ≤ r; exact le_rfl
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at hy
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  refine ⟨y-k • (2*π),?_,?_⟩
  · rw [AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,sub_zero]
  · have h := mem_closedBall.mp hk
    rw [Real.dist_eq] at h
    exact (by rwa [show y-k • (2*π)-t=y-(t+k • (2*π)) by abel] : |y-k • (2*π)-t|≤r) |>.trans_lt hr

#print axioms not_ball_finite
end
end OSP.Pach
