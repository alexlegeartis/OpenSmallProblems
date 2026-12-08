import BarkerTangentBase
import BarkerProfileAbstract

open Set
namespace OSP.Barker

theorem direction_continuous : Continuous direction := by
  unfold direction
  fun_prop

theorem onTangent_continuous_x (r t : ℝ) : Continuous (fun x => onTangent r x t) :=
  direction_continuous.mul continuous_const

theorem onTangent_continuous_t (r x : ℝ) : Continuous (onTangent r x) := by
  unfold onTangent
  fun_prop

theorem onTangent_periodic (r x t : ℝ) :
    onTangent r (x+2*Real.pi) t = onTangent r x t := by
  simp only [onTangent,direction_periodic]

theorem onTangent_affine (r x t u : ℝ) :
    onTangent r x (u*t) = (1-u) • onTangent r x 0 + u • onTangent r x t := by
  simp [onTangent,Complex.real_smul]
  ring

theorem onTangent_dist (r x s t : ℝ) :
    dist (onTangent r x s) (onTangent r x t) = |s-t| := by
  rw [dist_eq_norm]
  have he : onTangent r x s - onTangent r x t = direction x * (((s-t:ℝ):ℂ)*Complex.I) := by
    simp [onTangent]
    ring
  rw [he,Complex.norm_mul,direction_norm,one_mul,Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

structure TangentProfile (K : Set ℂ) (r : ℝ) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  a_pos : ∀ x, 0<a x
  b_pos : ∀ x, 0<b x
  a_cont : Continuous a
  b_cont : Continuous b
  slice_iff : ∀ x t, onTangent r x t ∈ K ↔ t ∈ Icc (-(b x)) (a x)
  a_boundary : ∀ x, onTangent r x (a x) ∉ interior K
  b_boundary : ∀ x, onTangent r x (-(b x)) ∉ interior K

noncomputable def tangentProfileOf {K : Set ℂ} {r : ℝ} (hr : 0<r)
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hd : Metric.closedBall (0:ℂ) r ⊆ interior K) : TangentProfile K r := by
  let hExists := hK.isBounded.exists_pos_norm_le
  let B := Classical.choose hExists
  have hBp : 0 < B := (Classical.choose_spec hExists).1
  have hB : ∀ z ∈ K, ‖z‖ ≤ B := (Classical.choose_spec hExists).2
  have hpos (x : ℝ) : onTangent r x 0 ∈ interior K :=
    tangent_at_zero_inside hr hd x
  have hbound (x t : ℝ) (h : onTangent r x t ∈ K) : |t|≤B := by
    have hn := hB _ h
    have hs := tangent_norm_sq r x t
    rw [← sq_abs t] at hs
    nlinarith [sq_nonneg r,abs_nonneg t,norm_nonneg (onTangent r x t),
      mul_self_le_mul_self (norm_nonneg (onTangent r x t)) hn]
  let A := positiveArmOf K hK.isClosed hc (onTangent r)
    (onTangent_continuous_x r) (onTangent_continuous_t r) hpos
    (onTangent_affine r) B (fun x t ht h => (le_abs_self t).trans (hbound x t h))
  let D := positiveArmOf K hK.isClosed hc (fun x t => onTangent r x (-t))
    (fun t => onTangent_continuous_x r (-t))
    (fun x => (onTangent_continuous_t r x).comp continuous_neg)
    (fun x => by simpa using hpos x)
    (fun x t u => by simpa only [neg_zero,mul_neg] using onTangent_affine r x (-t) u) B
    (fun x t ht h => (by simpa only [abs_neg] using (le_abs_self t).trans (by simpa using hbound x (-t) h)))
  refine ⟨A.a,D.a,A.pos,D.pos,A.continuous,D.continuous,?_,A.boundary,D.boundary⟩
  intro x t
  by_cases ht : 0≤t
  · have ha := A.mem_iff x t ht
    change onTangent r x t ∈ K ↔ t≤A.a x at ha
    rw [ha]
    exact ⟨fun h => ⟨by linarith [D.pos x],h⟩,And.right⟩
  · have hb := D.mem_iff x (-t) (by linarith)
    change onTangent r x (-(-t)) ∈ K ↔ -t≤D.a x at hb
    rw [neg_neg] at hb
    rw [hb]
    exact ⟨fun h => ⟨by linarith,by linarith [A.pos x]⟩,fun h => by linarith [h.1]⟩

namespace TangentProfile
variable {K : Set ℂ} {r : ℝ} (P : TangentProfile K r)

theorem a_mem (x : ℝ) : onTangent r x (P.a x) ∈ K :=
  (P.slice_iff x _).mpr ⟨by linarith [P.a_pos x,P.b_pos x],le_rfl⟩

theorem b_mem (x : ℝ) : onTangent r x (-(P.b x)) ∈ K :=
  (P.slice_iff x _).mpr ⟨le_rfl,by linarith [P.a_pos x,P.b_pos x]⟩

theorem a_periodic (x : ℝ) : P.a (x+2*Real.pi) = P.a x := by
  have h := P.a_mem (x+2*Real.pi)
  rw [onTangent_periodic] at h
  have h' := P.a_mem x
  rw [← onTangent_periodic r x] at h'
  exact le_antisymm ((P.slice_iff x _).mp h).2 ((P.slice_iff _ _).mp h').2

theorem b_periodic (x : ℝ) : P.b (x+2*Real.pi) = P.b x := by
  have h := P.b_mem (x+2*Real.pi)
  rw [onTangent_periodic] at h
  have h' := P.b_mem x
  rw [← onTangent_periodic r x] at h'
  have h1 := ((P.slice_iff x _).mp h).1
  have h2 := ((P.slice_iff _ _).mp h').1
  linarith

theorem chord_length (x : ℝ) :
    dist (onTangent r x (P.a x)) (onTangent r x (-(P.b x))) = P.a x+P.b x := by
  rw [onTangent_dist,sub_neg_eq_add,abs_of_pos (add_pos (P.a_pos x) (P.b_pos x))]

end TangentProfile

#print axioms tangentProfileOf
#print axioms TangentProfile.chord_length
end OSP.Barker
