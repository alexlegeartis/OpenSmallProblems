import PalCircumcontactEntry
import PalCircumcontactShapeStats

namespace OSP.PalCircumcontact
open Set
open scoped BigOperators
noncomputable section

structure GeometryCertificateInputs (p : Fin 4 → Space) (d R t b f : ℝ) : Prop where
  t_nonneg : 0≤t
  t_valid : t≤normSq3 (offShape p d)
  edge_nonneg : 0≤b
  edge_le_E : b≤deficitSum p d
  edge_exists : ∃ i j : Fin 4, i≠j ∧ b≤deficit p d i j
  F_nonneg : 0≤f
  F_valid : f≤max 0 (6*t-(deficitSum p d)^2/3)
  det_lower : (1-deficitSum p d)*(1+deficitSum p d/2) ≤ (gramShape p d).det
  det_upper : let m := 1-deficitSum p d/6
    (gramShape p d).det≤min (m^3) (detCapValue m f)
  certificate : 569/2500 <
    evalReal (realInputs (deficitSum p d) (xi R d) t b f) lowerExpr

theorem certificate_witness_for_geometry {K : Set Space} {d R : ℝ} {p : Fin 4 → Space}
    {w : Fin 4 → ℝ} (H : EntryData K d R p w) :
    ∃ t b f : ℝ, GeometryCertificateInputs p d R t b f := by
  let E := deficitSum p d
  let X := xi R d
  have hd : 0<d := by linarith only [H.large_diam]
  have hE : E<1 := H.E_hi.trans (by norm_num)
  have hp (i j : Fin 4) : ‖p i-p j‖≤d := H.diam _ (H.contacts i).1 _ (H.contacts j).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.matrix_gate
  obtain ⟨t,b,f,ht,ht0,hb,hbE,hb',hf,hf0,hcert⟩ :=
    scalar_circumcontact_569 E X ⟨H.E_lo,H.E_hi.le⟩ ⟨H.xi_lo,H.xi_hi.le⟩ h₁ h₂
  have hT := shape_T_bound_of_gate E X (normSq3 (offShape p d)) t hE (form3_nonneg _)
    h₁ h₂ h₃ h₄ H.E_lo ht0
  have hEdge := witness_edge_deficit p d b t hd hp hbE hb' hT
  have hF : f≤max 0 (6*t-E^2/3) :=
    shape_F_bound_of_witness E X t b f _ (le_max_left _ _) (le_max_right _ _) hf0
  exact ⟨t,b,f,⟨ht,hT,hb,hbE,hEdge,hf,hF,
    actual_shape_det_lower p d hd hp hE.le,shape_det_upper_from_witness p d t f hd hp hE.le hT hf hF,hcert⟩⟩

#print axioms certificate_witness_for_geometry
end
end OSP.PalCircumcontact
