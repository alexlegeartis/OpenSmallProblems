import AxialityNormalizedTheorem
namespace OSP.Axiality
open MeasureTheory
open scoped Matrix ENNReal

def rot (a b : ℝ) (p : Point) : Point := (a*p.1-b*p.2,b*p.1+a*p.2)
def frame (w : Point) (a b : ℝ) (p : Point) : Point := w+rot a b p

lemma rot_inverse {a b : ℝ} (hu : a^2+b^2=1) (p : Point) :
    rot a (-b) (rot a b p)=p := by
  apply Prod.ext <;> dsimp [rot] <;> nlinarith [congrArg (·*p.1) hu,congrArg (·*p.2) hu]

lemma frame_inverse {a b : ℝ} (hu : a^2+b^2=1) (w p : Point) :
    rot a (-b) (frame w a b p-w)=p := by
  rw [frame,add_sub_cancel_left,rot_inverse hu]

lemma frame_inv_surj {a b : ℝ} (hu : a^2+b^2=1) (w p : Point) :
    frame w a b (rot a (-b) (p-w))=p := by
  have h : a^2+(-b)^2=1 := by simpa using hu
  unfold frame
  have e := rot_inverse h (p-w)
  rw [neg_neg] at e
  rw [e,add_comm,sub_add_cancel]

lemma rot_dot {a b : ℝ} (hu : a^2+b^2=1) (p q : Point) :
    dot2 (rot a b p) (rot a b q)=dot2 p q := by
  have e : dot2 (rot a b p) (rot a b q)=(a^2+b^2)*dot2 p q := by
    simp [rot,dot2]; ring
  rw [e,hu,one_mul]

lemma frame_sub (w : Point) (a b : ℝ) (p q : Point) :
    frame w a b p-frame w a b q=rot a b (p-q) := by
  apply Prod.ext <;> simp [frame,rot] <;> ring

lemma rot_mirror {a b : ℝ} (hu : a^2+b^2=1) (v p : Point) :
    rot a b (axisMirror v p)=axisMirror (rot a b v) (rot a b p) := by
  unfold axisMirror
  rw [rot_dot hu,rot_dot hu]
  apply Prod.ext <;> simp [rot,smul_eq_mul] <;> ring

lemma frame_mirror {a b : ℝ} (hu : a^2+b^2=1) (w O v P : Point) :
    frame w a b (axisMirrorAt O v P) =
      axisMirrorAt (frame w a b O) (rot a b v) (frame w a b P) := by
  unfold axisMirrorAt
  rw [frame_sub,← rot_mirror hu]
  apply Prod.ext <;> simp [frame,rot] <;> ring

lemma rot_preserving {a b : ℝ} (hu : a^2+b^2=1) :
    MeasurePreserving (rot a b) volume (volume : Measure Point) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a,-b;b,a]
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have hdet : A.det=1 := by
    rw [Matrix.det_fin_two]
    simpa [A,pow_two] using hu
  have hm : MeasurePreserving (Matrix.toLin' A) volume volume := by
    refine ⟨(Matrix.toLin' A).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp [hdet]),hdet]
    norm_num
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hh := he.comp (hm.comp (he.symm e))
  have hc : rot a b = e ∘ (Matrix.toLin' A) ∘ e.symm := by
    funext P
    apply Prod.ext <;>
      simp [e,A,rot,MeasurableEquiv.finTwoArrow,Matrix.toLin'_apply,Matrix.mulVec,
        dotProduct,Fin.sum_univ_two] <;> ring
  rwa [hc]

lemma frame_preserving {a b : ℝ} (hu : a^2+b^2=1) (w : Point) :
    MeasurePreserving (frame w a b) volume (volume : Measure Point) := by
  have h : MeasurePreserving (fun p : Point => w+p) volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) w.1).prod
      (measurePreserving_add_left (volume : Measure ℝ) w.2)
  exact h.comp (rot_preserving hu)

lemma frame_measurable (w : Point) (a b : ℝ) : Measurable (frame w a b) := by
  unfold frame rot
  fun_prop

lemma rot_ne_zero {a b : ℝ} (hu : a^2+b^2=1) {v : Point} (hv : v≠0) : rot a b v≠0 := by
  intro h
  apply hv
  have e := congrArg (rot a (-b)) h
  rw [rot_inverse hu] at e
  exact e.trans (by apply Prod.ext <;> simp [rot])

lemma frame_preimage_compact {a b : ℝ} (hu : a^2+b^2=1) (w : Point)
    {K : Set Point} (hK : IsCompact K) : IsCompact (frame w a b ⁻¹' K) := by
  have e : frame w a b ⁻¹' K = (fun p => rot a (-b) (p-w)) '' K := by
    ext p
    constructor
    · intro h
      exact ⟨frame w a b p,h,frame_inverse hu w p⟩
    · rintro ⟨q,hq,rfl⟩
      change frame w a b (rot a (-b) (q-w))∈K
      rwa [frame_inv_surj hu]
  rw [e]
  exact hK.image (by unfold rot; fun_prop)

lemma frame_preimage_convex {a b : ℝ} (w : Point)
    {K : Set Point} (hK : Convex ℝ K) : Convex ℝ (frame w a b ⁻¹' K) := by
  intro p hp q hq x y hx hy hxy
  have e : frame w a b (x • p+y • q)=x • frame w a b p+y • frame w a b q := by
    apply Prod.ext <;> simp [frame,rot,smul_eq_mul] <;>
      nlinarith [congrArg (·*w.1) hxy,congrArg (·*w.2) hxy]
  change frame w a b (x • p+y • q)∈K
  rw [e]
  exact hK hp hq hx hy hxy

theorem transport_frame_result {a b : ℝ} (hu : a^2+b^2=1) (w : Point)
    {K : Set Point} (hK : MeasurableSet K)
    (h : let Q := frame w a b ⁻¹' K
      ∃ O v : Point, v≠0 ∧ (5/7)*(volume Q).toReal <
        (volume (Q∩axisMirrorAt O v ⁻¹' Q)).toReal) :
    ∃ O v : Point, v≠0 ∧ (5/7)*(volume K).toReal <
      (volume (K∩axisMirrorAt O v ⁻¹' K)).toReal := by
  obtain ⟨O,v,hv,hB⟩ := h
  refine ⟨frame w a b O,rot a b v,rot_ne_zero hu hv,?_⟩
  change (5/7)*(volume (frame w a b ⁻¹' K)).toReal < _ at hB
  have he : frame w a b ⁻¹' K ∩ axisMirrorAt O v ⁻¹' (frame w a b ⁻¹' K) =
      frame w a b ⁻¹' (K∩axisMirrorAt (frame w a b O) (rot a b v) ⁻¹' K) := by
    ext p
    change (_∈K ∧ frame w a b (axisMirrorAt O v p)∈K) ↔
      (_∈K ∧ axisMirrorAt (frame w a b O) (rot a b v) (frame w a b p)∈K)
    rw [frame_mirror hu]
  rw [he] at hB
  have hw := frame_preserving hu w
  have hm := (axisMirrorAt_preserving (frame w a b O) (rot_ne_zero hu hv)).measurable
  rw [← Measure.map_apply hw.measurable hK,
    ← Measure.map_apply hw.measurable (hK.inter (hK.preimage hm)),hw.map_eq] at hB
  exact hB

#print axioms transport_frame_result
end OSP.Axiality
