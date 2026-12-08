import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NayarTkoczEquality
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ambientDilation (t : Coord n) : Amb n ≃ₗ[ℝ] Amb n where
  toFun x := WithLp.toLp 2 (fun i => Real.exp (t i) * x i)
  invFun x := WithLp.toLp 2 (fun i => Real.exp (-t i) * x i)
  left_inv x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Real.exp (-t i) * (Real.exp (t i) * x i) = _
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rfl
  right_inv x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Real.exp (t i) * (Real.exp (-t i) * x i) = _
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rfl
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Real.exp (t i) * (x i + y i) = _
    simp [mul_add]
  map_smul' r x := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change Real.exp (t i) * (r * x i) = _
    simp [mul_left_comm]

theorem ambientDilation_apply (t : Coord n) (x : Amb n) (i : Fin n) :
    ambientDilation t x i = Real.exp (t i) * x i := rfl

theorem ambientDilation_inverse_apply (t : Coord n) (x : Amb n) (i : Fin n) :
    (ambientDilation t).symm x i = Real.exp (-t i) * x i := rfl

def intrinsicRows (H : Submodule ℝ (Amb n)) (i : Fin n) : H →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp H.subtypeL

theorem intrinsicRows_injective (H : Submodule ℝ (Amb n)) :
    RowInjective (intrinsicRows H) := by
  intro x y h
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  funext i
  exact congrFun h i

def lpBall (n : ℕ) (p : ℝ) : Set (Amb n) := {x | ∑ i, |x i|^p ≤ 1}

def intrinsicSection (H : Submodule ℝ (Amb n)) (p : ℝ) (t : Coord n) : Set H :=
  {x | (x : Amb n) ∈ ambientDilation t '' lpBall n p}

theorem intrinsicSection_eq (H : Submodule ℝ (Amb n)) (p : ℝ) (t : Coord n) :
    intrinsicSection H p t = Section (fun i => intrinsicRows H i) p t := by
  ext x
  change ((x : Amb n) ∈ ambientDilation t '' lpBall n p) ↔ _
  rw [show ambientDilation t '' lpBall n p = (ambientDilation t).symm ⁻¹' lpBall n p from
    (ambientDilation t).toEquiv.image_eq_preimage_symm _]
  change (∑ i, |(ambientDilation t).symm (x : Amb n) i|^p ≤ 1) ↔
    (∑ i, (Real.exp (-t i) * |(x : Amb n) i|)^p ≤ 1)
  simp_rw [ambientDilation_inverse_apply, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem intrinsicInvariant_iff (H : Submodule ℝ (Amb n)) (d : Coord n) :
    DilationInvariant (intrinsicRows H) d ↔ ambientDilation d '' (H : Set (Amb n)) = H := by
  constructor
  · rintro ⟨L,hL⟩
    have he (x : H) : ambientDilation d (x : Amb n) = (L x : Amb n) := by
      apply (WithLp.equiv 2 _).injective
      funext i
      exact (hL i x).symm
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact he ⟨y,hy⟩ ▸ (L ⟨y,hy⟩).property
    · intro hx
      refine ⟨(L.symm ⟨x,hx⟩ : H).val,(L.symm ⟨x,hx⟩).property,?_⟩
      rw [he, LinearEquiv.apply_symm_apply]
  · intro he
    have hm (x : H) : ambientDilation d (x : Amb n) ∈ H := by
      change ambientDilation d (x : Amb n) ∈ (H : Set (Amb n))
      rw [← he]
      exact ⟨x, x.property, rfl⟩
    let L : H →ₗ[ℝ] H :=
      ((ambientDilation d).toLinearMap.comp H.subtype).codRestrict H hm
    have hi : Function.Injective L := fun x y h =>
      Subtype.ext ((ambientDilation d).injective (congrArg Subtype.val h))
    have hs : Function.Surjective L := by
      intro x
      have hx : (x : Amb n) ∈ ambientDilation d '' (H : Set (Amb n)) := by rw [he]; exact x.property
      obtain ⟨y,hy,hh⟩ := hx
      exact ⟨⟨y,hy⟩, Subtype.ext hh⟩
    exact ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩, fun _ _ => rfl⟩

/-- Intrinsic Lebesgue volume of the actual section of the diagonally dilated unit Lp ball. -/
def intrinsicVolume (H : Submodule ℝ (Amb n)) (p : ℝ) (t : Coord n) : ℝ :=
  (volume (intrinsicSection H p t)).toReal

theorem nayar_tkocz (bm : LogBMInput) (prekopa : PrekopaInput) (dubuc : DubucInput)
    (H : Submodule ℝ (Amb n)) {p : ℝ} (hp : 0 < p) :
    (∀ t, 0 < intrinsicVolume H p t) ∧
    (∀ s t (l : ℝ), 0 < l → l < 1 →
      intrinsicVolume H p s^(1-l) * intrinsicVolume H p t^l ≤
        intrinsicVolume H p ((1-l) • s+l • t)) ∧
    (∀ s t (l : ℝ), 0 < l → l < 1 →
      let eq := intrinsicVolume H p s^(1-l) * intrinsicVolume H p t^l =
        intrinsicVolume H p ((1-l) • s+l • t)
      (eq ↔ ambientDilation (t-s) '' (H : Set (Amb n)) = H) ∧
      (eq ↔ BasisSums (a := intrinsicRows H) (t-s))) := by
  let V (t : Coord n) := (volume : Measure H) (Section (fun i => intrinsicRows H i) p t)
  have hV (t) : intrinsicVolume H p t = (V t).toReal := by
    rw [intrinsicVolume, intrinsicSection_eq]
  have hVpos (t) : 0 < V t :=
    volume.measure_pos_of_mem_nhds (section_neighborhood (intrinsicRows H) hp t)
  have hVfin (t) : V t ≠ ∞ :=
    (section_compact (intrinsicRows H) (intrinsicRows_injective H) hp t).measure_ne_top
  refine ⟨fun t => by rw [hV]; exact ENNReal.toReal_pos (hVpos t).ne' (hVfin t), ?_, ?_⟩
  · intro s t l hl hl'
    have hle := nayar_tkocz_section_logConcave bm prekopa (volume : Measure H) (intrinsicRows H)
      (intrinsicRows_injective H) hp s t l hl hl'
    simp only [hV, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hVfin _) hle
  · intro s t l hl hl'
    dsimp only
    simp only [hV, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
    have hf : V s^(1-l) * V t^l ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hl'.le) (hVfin s))
      (ENNReal.rpow_ne_top_of_nonneg hl.le (hVfin t))
    have hE : (V s^(1-l) * V t^l).toReal = (V ((1-l) • s+l • t)).toReal ↔
        V s^(1-l) * V t^l = V ((1-l) • s+l • t) := by
      constructor
      · intro he
        simpa only [ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal (hVfin _)] using congrArg ENNReal.ofReal he
      · exact congrArg ENNReal.toReal
    have hS := nayar_tkocz_section_eq_iff_basisSums bm dubuc (volume : Measure H) (intrinsicRows H)
      (intrinsicRows_injective H) hp s t hl hl'
    change (V s^(1-l) * V t^l = V ((1-l) • s+l • t) ↔ _) at hS
    have hI := (basisSums_iff_dilationInvariant (intrinsicRows_injective H) (t-s)).trans
       (intrinsicInvariant_iff H (t-s))
    exact ⟨hE.trans (hS.trans hI), hE.trans hS⟩

#print axioms nayar_tkocz
#print axioms intrinsicInvariant_iff
#print axioms intrinsicSection_eq
end
end OSP.NayarFull
