import BrannenVolume
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace OSP.Brannen
open MeasureTheory
open scoped RealInnerProductSpace

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def toEuc {n : ℕ} : (Fin n → ℝ) → Euc n := WithLp.toLp 2

noncomputable def perp {n : ℕ} (u : Fin n → ℝ) : Submodule ℝ (Euc n) :=
  (ℝ ∙ toEuc u)ᗮ

/-- Homogeneous brightness: Euclidean projection onto the hyperplane, with its own
orthonormally normalized Lebesgue measure, times the length of the normal. -/
noncomputable def brightness {n : ℕ} (K : Set (Fin n → ℝ)) (u : Fin n → ℝ) : ℝ :=
  if u = 0 then 0 else
    ‖toEuc u‖ * (volume ((fun x => WithLp.ofLp
      ((stdOrthonormalBasis ℝ (perp u)).repr ((perp u).orthogonalProjectionOnto (toEuc x))))
      '' K)).toReal

def bodyFromBrightness {n : ℕ} (b : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ u, dotR u x ≤ b u}

/-- Projection body, in the original coordinate chart. -/
noncomputable def projectionBody {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  bodyFromBrightness (brightness K)

def diagB {n : ℕ} (a : ℝ) (u : Fin n → ℝ) : ℝ :=
  a * ((∑ i, |u i|) + |∑ i, u i|)

theorem bodyFromBrightness_diag (n : ℕ) {a : ℝ} (ha : 0<a) :
    bodyFromBrightness (diagB (n:=n+1) a) = scaledSet a (diagonalZonotope (n+1)) := by
  ext x
  change (∀ u, dotR u x ≤ diagB a u) ↔ (fun i => a⁻¹*x i) ∈ diagonalZonotope (n+1)
  rw [diagonal_eq_support_halfspaces]
  have hdot (u : Fin (n+1) → ℝ) : dotR u (fun i => a⁻¹*x i) = a⁻¹ * dotR u x := by
    simp only [dotR,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  change _ ↔ ∀ u, dotR u (fun i => a⁻¹*x i) ≤ (∑ j, |u j|) + |∑ j,u j|
  apply forall_congr'
  intro u
  rw [hdot, ← div_eq_inv_mul, div_le_iff₀ ha, diagB, mul_comm a]

/-- Splitting the coordinates also splits the dot product. -/
theorem dotR_split {a b : ℕ} (u x : Fin (a+b) → ℝ) :
    dotR u x = dotR (splitFin a b u).1 (splitFin a b x).1 +
      dotR (splitFin a b u).2 (splitFin a b x).2 := by
  unfold dotR
  rw [← Fintype.sum_equiv (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b))
    (fun i => u (finSumFinEquiv i)*x (finSumFinEquiv i)) _ (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  have h (z : Fin (a+b) → ℝ) (j : Fin a ⊕ Fin b) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
        (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm z j =
      z (finSumFinEquiv j) := by
    simpa using MeasurableEquiv.piCongrLeft_apply_apply
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm (β := fun _ => ℝ) z
        (finSumFinEquiv j)
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj
  · change _ = (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
        finSumFinEquiv.symm u (Sum.inl j)) *
      (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
        finSumFinEquiv.symm x (Sum.inl j))
    rw [h,h]
  · change _ = (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
        finSumFinEquiv.symm u (Sum.inr j)) *
      (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
        finSumFinEquiv.symm x (Sum.inr j))
    rw [h,h]

theorem bodyFromBrightness_split {a b : ℕ}
    (f : (Fin a → ℝ) → ℝ) (g : (Fin b → ℝ) → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) :
    bodyFromBrightness (fun u : Fin (a+b) → ℝ => f (splitFin a b u).1 + g (splitFin a b u).2) =
      splitFin a b ⁻¹' Set.prod (bodyFromBrightness f) (bodyFromBrightness g) := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ)
  have he (x : Fin (a+b) → ℝ) : e x = splitFin a b x := rfl
  ext x
  change (∀ u, dotR u x ≤ f (splitFin a b u).1 + g (splitFin a b u).2) ↔
    (∀ v, dotR v (splitFin a b x).1 ≤ f v) ∧ (∀ w, dotR w (splitFin a b x).2 ≤ g w)
  simp only [dotR_split, ← he]
  have hz {n : ℕ} (v : Fin n → ℝ) : dotR 0 v=0 := by simp [dotR]
  constructor
  · intro h
    constructor
    · intro v
      simpa [hz,hg] using h (e.symm (v,0))
    · intro w
      simpa [hz,hf] using h (e.symm (0,w))
  · rintro ⟨h₁,h₂⟩ u
    exact add_le_add (h₁ _) (h₂ _)

/-- Coordinate form of the product of two convex bodies. -/
def blockProduct {a b : ℕ} (K : Set (Fin a → ℝ)) (L : Set (Fin b → ℝ)) :
    Set (Fin (a+b) → ℝ) :=
  splitFin a b ⁻¹' Set.prod K L

noncomputable def projectionRatio {n : ℕ} (K : Set (Fin n → ℝ)) : ℝ :=
  (volume (projectionBody K)).toReal / (volume K).toReal^(n-1)

lemma brightness_zero {n : ℕ} (K : Set (Fin n → ℝ)) : brightness K 0 = 0 := by
  simp [brightness]

/-- Separate the concrete volume comparison from the geometric identification of brightness. -/
theorem actual_comparison_from_brightness (h : CubeCDFTheorem)
    (h5 : ∀ u, brightness (core 5) u = diagB (coordinateFacetVolume 4) u)
    (h10 : ∀ u, brightness (core 10) u = diagB (coordinateFacetVolume 9) u)
    (hprod : ∀ u : Fin (5+5) → ℝ, brightness (blockProduct (core 5) (core 5)) u =
       coreVolume 5 * brightness (core 5) (splitFin 5 5 u).1 +
       coreVolume 5 * brightness (core 5) (splitFin 5 5 u).2) :
    projectionRatio (blockProduct (core 5) (core 5)) / projectionRatio (core 10) =
      181561972207/179919258048 := by
  obtain ⟨_,_,ha,hb⟩ := coreVolumes_exact h
  have hapos : 0 < coordinateFacetVolume 4 := by rw [ha]; norm_num
  have hbpos : 0 < coordinateFacetVolume 9 := by rw [hb]; norm_num
  have hcpos : 0 < coreVolume 5 := by rw [(coreVolumes_exact h).1]; norm_num
  have hd10 : projectionBody (core 10) =
      scaledSet (coordinateFacetVolume 9) (diagonalZonotope 10) := by
    unfold projectionBody
    rw [funext h10, bodyFromBrightness_diag 9 hbpos]
  have hgp : ∀ u : Fin (5+5) → ℝ, brightness (blockProduct (core 5) (core 5)) u =
      diagB (coreVolume 5 * coordinateFacetVolume 4) (splitFin 5 5 u).1 +
      diagB (coreVolume 5 * coordinateFacetVolume 4) (splitFin 5 5 u).2 := by
    intro u
    simp only [hprod u,h5,diagB]
    ring
  have hbig := bodyFromBrightness_diag 4 (mul_pos hcpos hapos)
  have hdP : projectionBody (blockProduct (core 5) (core 5)) =
      blockProduct (scaledSet (coreVolume 5 * coordinateFacetVolume 4) (diagonalZonotope 5))
        (scaledSet (coreVolume 5 * coordinateFacetVolume 4) (diagonalZonotope 5)) := by
    unfold projectionBody
    rw [funext hgp, bodyFromBrightness_split _ _
      (by simp [diagB]) (by simp [diagB]), hbig]
    rfl
  have hmes : MeasurableSet (core 5) := by
    rw [core_eq_cubeSlab]
    apply IsClosed.measurableSet
    rw [cubeSlab,Set.ofPred_and,Set.ofPred_and,coordinateCube_eq]
    exact isClosed_Icc.inter
      ((isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)).inter
        (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
  have hmes' : MeasurableSet (scaledSet (coreVolume 5 * coordinateFacetVolume 4)
      (diagonalZonotope 5)) := by
    rw [diagonalZonotope_eq]
    exact (spreadCube_closed _).measurableSet.preimage
      (measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply i)))
  unfold projectionRatio
  rw [hd10,hdP]
  unfold blockProduct
  rw [volume_splitFin _ _ _ _ hmes hmes,volume_splitFin _ _ _ _ hmes' hmes']
  simpa [zonotopeCompareNumerator,zonotopeCompareDenominator,volume_cartesian,coreVolume] using
    zone_volume_comparison h

#print axioms actual_comparison_from_brightness
#print axioms bodyFromBrightness_diag
#print axioms dotR_split
#print axioms bodyFromBrightness_split
end OSP.Brannen
