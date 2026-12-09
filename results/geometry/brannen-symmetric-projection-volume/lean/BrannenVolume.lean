import BrannenSupport

namespace OSP.Brannen
open MeasureTheory
open scoped ENNReal

def scaledSet {n : ℕ} (a : ℝ) (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun x => fun i => a⁻¹*x i) ⁻¹' K

theorem volume_scaledSet {n : ℕ} {a : ℝ} (ha : 0<a)
    {K : Set (Fin n → ℝ)} (hK : MeasurableSet K) :
    volume (scaledSet a K) = ENNReal.ofReal (a^n)*volume K := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun _ => a⁻¹)
  have hdet : D.det = (a⁻¹)^n := by simp [D,Matrix.det_diagonal,Finset.prod_const]
  have hm : D.det ≠ 0 := by rw [hdet]; positivity
  have hfun : (⇑(Matrix.toLin' D) : (Fin n → ℝ) → (Fin n → ℝ)) =
    (fun x => fun i => a⁻¹*x i) := by
    funext x i
    simp [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hm
  have hmeas : Measurable (Matrix.toLin' D) := (Matrix.toLin' D).continuous_on_pi.measurable
  have hv := congrArg (fun (μ : Measure (Fin n → ℝ)) => μ K) hmap
  rw [Measure.map_apply hmeas hK, Measure.smul_apply,hdet] at hv
  simp only [inv_pow,inv_inv,abs_of_pos (pow_pos ha n)] at hv
  simpa only [scaledSet, hfun, smul_eq_mul] using hv

lemma spreadCube_closed (n : ℕ) : IsClosed (spreadCube n) := by
  simp only [spreadCube,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
      ((continuous_apply i).sub (continuous_apply j)) continuous_const)

theorem volume_scaledDiagonal (n : ℕ) {a : ℝ} (ha : 0<a) :
    volume (scaledSet a (diagonalZonotope (n+1))) =
      ENNReal.ofReal (a^(n+1))*(((n:ℝ≥0∞)+2)*2^(n+1)) := by
  rw [volume_scaledSet ha (by rw [diagonalZonotope_eq]; exact (spreadCube_closed _).measurableSet),
    volume_diagonalZonotope]

theorem volume_cartesian {a b : ℕ}
    (K : Set (Fin a → ℝ)) (L : Set (Fin b → ℝ)) :
    volume (Set.prod K L) = volume K * volume L :=
  Measure.prod_prod _ _

def splitFin (a b : ℕ) :
    (Fin (a+b) → ℝ) → (Fin a → ℝ) × (Fin b → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ) ∘
    (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
      (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm)

theorem measurePreserving_splitFin (a b : ℕ) :
    MeasurePreserving (splitFin a b) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).comp
    (volume_measurePreserving_piCongrLeft _ (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm)

theorem volume_splitFin (a b : ℕ) (A : Set (Fin a → ℝ)) (B : Set (Fin b → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume (splitFin a b ⁻¹' (Set.prod A B)) = volume A * volume B := by
  have h := measurePreserving_splitFin a b
  calc
    _ = (Measure.map (splitFin a b) (volume : Measure (Fin (a+b) → ℝ))) (Set.prod A B) :=
      (Measure.map_apply h.measurable (show MeasurableSet (Set.prod A B) from hA.prod hB)).symm
    _ = volume (Set.prod A B) := by rw [h.map_eq]
    _ = _ := volume_cartesian A B

noncomputable def zonotopeCompareNumerator (h : CubeCDFTheorem) : ℝ :=
  (volume (Set.prod
    (scaledSet (coreVolume 5 * coordinateFacetVolume 4) (diagonalZonotope 5))
    (scaledSet (coreVolume 5 * coordinateFacetVolume 4) (diagonalZonotope 5)))).toReal

noncomputable def zonotopeCompareDenominator (h : CubeCDFTheorem) : ℝ :=
  (volume (scaledSet (coordinateFacetVolume 9) (diagonalZonotope 10))).toReal

theorem zone_volume_comparison (h : CubeCDFTheorem) :
    ((zonotopeCompareNumerator h /
      ((volume (Set.prod (core 5) (core 5))).toReal)^9) /
      (zonotopeCompareDenominator h / (coreVolume 10)^9)) =
        181561972207/179919258048 := by
  obtain ⟨h5,h10,h4,h9⟩ := coreVolumes_exact h
  unfold zonotopeCompareNumerator zonotopeCompareDenominator
  rw [volume_cartesian,volume_cartesian,ENNReal.toReal_mul,ENNReal.toReal_mul]
  change _ * _ / (coreVolume 5 * coreVolume 5)^9 /
    (_ / (coreVolume 10)^9) = _
  rw [h5,h10,h4,h9]
  rw [show diagonalZonotope 5 = diagonalZonotope (4+1) by rfl,
    show diagonalZonotope 10 = diagonalZonotope (9+1) by rfl,
    volume_scaledDiagonal 4 (by norm_num),volume_scaledDiagonal 9 (by norm_num)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal]

#print axioms zone_volume_comparison
#print axioms volume_scaledDiagonal
#print axioms volume_cartesian
end OSP.Brannen
