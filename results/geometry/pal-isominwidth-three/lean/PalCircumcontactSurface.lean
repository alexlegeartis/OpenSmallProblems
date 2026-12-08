import PalCircumcontactProjectionFull
import Mathlib.Tactic

namespace OSP.PalCircumcontact
open Set MeasureTheory Metric
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section
local notation "R3" => EuclideanSpace ℝ (Fin 3)
abbrev UnitDirections3 := {u : R3 // ‖u‖ = 1}

def projectionArea3 (K : Set R3) (u : UnitDirections3) : ℝ≥0∞ :=
  let F := (ℝ ∙ (u : R3) : Submodule ℝ R3)ᗮ
  volume (F.orthogonalProjectionOnto '' K)

def supportRelative3 (K : Set R3) (c : R3) (u : UnitDirections3) : ℝ :=
  sSup ((fun x : R3 => ⟪(u : R3), x - c⟫) '' K)

/-- The normalized Cauchy mean-projection formula and Minkowski's support-integral
formula for the surface area measure.  The class of bodies here contains a ball
about the reference point, so the latter is expressed as a nonnegative integral. -/
def CauchyMinkowski3 : Prop :=
  ∀ (K : Set R3), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∃ (σ S : Measure UnitDirections3), σ univ = 1 ∧
      4 * (∫⁻ u, projectionArea3 K u ∂σ) = S univ ∧
      ∀ c ∈ K, (∫⁻ u, ENNReal.ofReal (supportRelative3 K c u) ∂S) = 3 * volume K

theorem projection_area_ge_of_pal (hPal : PlanarPal1921)
    (K : Set R3) (hKm : IsCompact K) (hK : Convex ℝ K)
    (hW : ∀ u : R3, ‖u‖=1 → ∃ x∈K, ∃ y∈K, (1:ℝ)≤⟪u,x-y⟫)
    (u : UnitDirections3) :
    ENNReal.ofReal (1/Real.sqrt 3) ≤ projectionArea3 K u := by
  let A : Submodule ℝ R3 := ℝ ∙ (u : R3)
  let F := Aᗮ
  have hu : ‖(u : R3)‖=1 := u.property
  have hFdim : Module.finrank ℝ F=2 := by
    have hu' : (u : R3) ≠ 0 := by intro he; simp [he] at hu
    have hh := A.finrank_add_finrank_orthogonal
    have ha : Module.finrank ℝ A=1 := finrank_span_singleton hu'
    change Module.finrank ℝ A+Module.finrank ℝ F=Module.finrank ℝ R3 at hh
    rw [ha] at hh
    have hs : Module.finrank ℝ R3 = 3 := by simp
    omega
  let P := F.orthogonalProjectionOnto '' K
  have hPc : IsCompact P := hKm.image F.orthogonalProjectionOnto.continuous
  have hPv : Convex ℝ P := hK.linear_image F.orthogonalProjectionOnto.toLinearMap
  have hPw (v : F) (hv : ‖v‖=1) : ∃ a∈P, ∃ b∈P, (1:ℝ)≤⟪v,a-b⟫ := by
    obtain ⟨a,ha,b,hb,hh⟩ := hW (v : R3) hv
    refine ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,?_⟩
    rw [←map_sub]
    exact (F.inner_orthogonalProjectionOnto_eq_of_mem_left v (a-b)).symm ▸ hh
  exact hPal F hFdim P hPc hPv hPw

theorem support_ge_ball (K : Set R3) (hKm : IsCompact K)
    (c : R3) (r : ℝ) (hr : 0 ≤ r) (hball : closedBall c r ⊆ K)
    (u : UnitDirections3) : r ≤ supportRelative3 K c u := by
  let x := c + r • (u : R3)
  have hx : x ∈ closedBall c r := by
    change dist (c+r • (u : R3)) c ≤ r
    rw [dist_eq_norm]
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, u.property]
  have hcont : Continuous (fun x : R3 => ⟪(u : R3), x-c⟫) := by fun_prop
  have hsup := le_csSup (hKm.image hcont).bddAbove
    (Set.mem_image_of_mem (fun x : R3 => ⟪(u : R3), x-c⟫) (hball hx))
  have he : ⟪(u : R3), x-c⟫ = r := by
    simp [x, inner_smul_right, u.property]
  exact he ▸ hsup

theorem inball_bound_from_surface (hPal : PlanarPal1921) (hSurface : CauchyMinkowski3)
    (K : Set R3) (hKm : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hW : ∀ u : R3, ‖u‖=1 → ∃ x∈K, ∃ y∈K, (1:ℝ)≤⟪u,x-y⟫)
    (c : R3) (r : ℝ) (hr : 0 ≤ r) (hball : closedBall c r ⊆ K) :
    4 * r / Real.sqrt 3 ≤ 3 * (volume K).toReal := by
  obtain ⟨σ,S,hσ,hC,hM⟩ := hSurface K hKm hK hi
  have hca : ENNReal.ofReal (1 / Real.sqrt 3) ≤ ∫⁻ u, projectionArea3 K u ∂σ := by
    have z := lintegral_mono (μ := σ) (fun u => projection_area_ge_of_pal hPal K hKm hK hW u)
    simpa [lintegral_const,hσ] using z
  have hSa : 4 * ENNReal.ofReal (1 / Real.sqrt 3) ≤ S univ := by
    rw [←hC]
    exact mul_le_mul' le_rfl hca
  have hsup : ENNReal.ofReal r * S univ ≤ 3 * volume K := by
    rw [←hM c (hball (mem_closedBall_self hr))]
    have z := lintegral_mono (μ := S)
      (fun u => ENNReal.ofReal_le_ofReal (support_ge_ball K hKm c r hr hball u))
    simpa [lintegral_const] using z
  have hnum : ENNReal.ofReal (4 * r / Real.sqrt 3) ≤ 3 * volume K := by
    calc
      ENNReal.ofReal (4 * r / Real.sqrt 3) =
          ENNReal.ofReal r * (4 * ENNReal.ofReal (1 / Real.sqrt 3)) := by
        rw [show 4*r/Real.sqrt 3 = r*(4*(1/Real.sqrt 3)) by ring]
        rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      _ ≤ ENNReal.ofReal r * S univ := mul_le_mul' le_rfl hSa
      _ ≤ _ := hsup
  have hfinite : (3 : ℝ≥0∞) * volume K ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hKm.measure_ne_top
  have hout := (ENNReal.ofReal_le_iff_le_toReal hfinite).1 hnum
  simpa [ENNReal.toReal_mul] using hout

#print axioms inball_bound_from_surface
end
end OSP.PalCircumcontact
