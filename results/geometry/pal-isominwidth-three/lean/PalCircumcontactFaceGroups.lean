import PalCircumcontactHeron
import PalCircumcontactWitness

namespace OSP.PalCircumcontact
open Set Finset
open scoped BigOperators
noncomputable section

theorem support_weight_pair_bound {K : Set Space} {d R : ℝ} {p : Fin 4 → Space}
    {w : Fin 4 → ℝ} (H : EntryData K d R p w) (i j : Fin 4) (b : ℝ)
    (hb : 0≤b) (hbe : b≤deficit p d i j) :
    w i+w j ≤ 2*((1+xi R d)/4)/(1+b) := by
  let e := deficit p d
  let ℓ := (1+xi R d)/4
  have hd : 0<d := by linarith only [H.large_diam]
  have hp (i j : Fin 4) : ‖p i-p j‖≤d := H.diam _ (H.contacts i).1 _ (H.contacts j).1
  have hwp (k : Fin 4) : 0≤w k := (H.contacts k).2.2.le
  have hr₁ := deficit_row p w R d hd (fun j => (H.contacts j).2.1) H.sum H.balanced i
  have hr₂ := deficit_row p w R d hd (fun j => (H.contacts j).2.1) H.sum H.balanced j
  have hb₁ : w j*e i j ≤ ∑ k,w k*e i k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hwp k) (deficit_nonneg p d hd hp i k)) (Finset.mem_univ j)
  have hb₂ : w i*e j i ≤ ∑ k,w k*e j k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hwp k) (deficit_nonneg p d hd hp j k)) (Finset.mem_univ i)
  have he : e j i=e i j := deficit_symm p d j i
  rw [he] at hb₂
  change _ ≤ 2*ℓ/(1+b)
  apply (le_div_iff₀ (by positivity : 0<1+b)).2
  have hc := mul_le_mul_of_nonneg_left hbe (add_nonneg (hwp i) (hwp j))
  change w i+(∑ k,w k*e i k)=ℓ at hr₁
  change w j+(∑ k,w k*e j k)=ℓ at hr₂
  nlinarith only [hc,hb₁,hb₂,hr₁,hr₂]

theorem faceRoot_antitone (s E : ℝ) (hs : 0≤s) (hse : s≤E) :
    faceRoot E≤faceRoot s := by
  unfold faceRoot
  apply Real.sqrt_le_sqrt
  have hh := pow_le_pow_left₀ hs hse 2
  linarith only [hh,hse]

theorem tetra_face_lower_from_deficit (p : Fin 4 → Space) (d : ℝ) (hd : 0 < d)
    (hp : ∀ i j, ‖p i-p j‖≤d) (i : Fin 4)
    (hi : tetraFaceDeficit p d i≤39/100) :
    d^2/4*faceRoot (tetraFaceDeficit p d i) ≤ tetraFaceArea p i := by
  have hE := deficit_nonneg p d hd hp
  have h₁ : ‖p (i+2)-p (i+1)‖^2=d^2*(1-deficit p d (i+1) (i+2)) := by
    rw [norm_sub_rev]
    exact deficit_eq_from_edge p d hd _ _ (by fin_cases i <;> decide)
  have h₂ : ‖p (i+3)-p (i+1)‖^2=d^2*(1-deficit p d (i+1) (i+3)) := by
    rw [norm_sub_rev]
    exact deficit_eq_from_edge p d hd _ _ (by fin_cases i <;> decide)
  have h₃ : ‖p (i+2)-p (i+3)‖^2=d^2*(1-deficit p d (i+2) (i+3)) :=
    deficit_eq_from_edge p d hd _ _ (by fin_cases i <;> decide)
  exact face_area_lower_deficits _ _ _ d _ _ _ hd.le (hE _ _) (hE _ _) (hE _ _) h₁ h₂ h₃ hi

theorem opposite_face_lower_bounds {K : Set Space} {d R : ℝ} {p : Fin 4→Space}
    {w : Fin 4→ℝ} (H : EntryData K d R p w) (i j : Fin 4) (b : ℝ)
    (hb : 0≤b) (hbe : b≤deficit p d i j) :
    let E := deficitSum p d
    (∀ k, d^2/4*faceRoot E ≤ tetraFaceArea p k) ∧
      (d^2/4*faceRoot (E-b) ≤ tetraFaceArea p i ∧
        d^2/4*faceRoot (E-b) ≤ tetraFaceArea p j) := by
  let E := deficitSum p d
  have hd : 0<d := by linarith only [H.large_diam]
  have hp (i j : Fin 4) : ‖p i-p j‖≤d := H.diam _ (H.contacts i).1 _ (H.contacts j).1
  have hz (k : Fin 4) : 0≤tetraFaceDeficit p d k := by
    unfold tetraFaceDeficit
    exact add_nonneg (add_nonneg (deficit_nonneg p d hd hp _ _)
      (deficit_nonneg p d hd hp _ _)) (deficit_nonneg p d hd hp _ _)
  have hu (k : Fin 4) : tetraFaceDeficit p d k≤E := by
    change _≤deficitSum p d
    rw [←face_deficit_partition p d k]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun l _ => deficit_nonneg p d hd hp k l))
  have hbound (k : Fin 4) (S : ℝ) (hS : tetraFaceDeficit p d k≤S) :
      d^2/4*faceRoot S≤tetraFaceArea p k :=
    (mul_le_mul_of_nonneg_left (faceRoot_antitone _ _ (hz k) hS) (by positivity)).trans
      (tetra_face_lower_from_deficit p d hd hp k ((hu k).trans H.E_hi.le))
  refine ⟨fun k => hbound k E (hu k),hbound i (E-b) ?_,hbound j (E-b) ?_⟩
  · have hh : deficit p d i j ≤ ∑ l,deficit p d i l :=
      Finset.single_le_sum (fun l _ => deficit_nonneg p d hd hp i l) (Finset.mem_univ j)
    have he := face_deficit_partition p d i
    change _ = E at he
    linarith only [hh,he,hbe]
  · have hbe' := hbe
    rw [deficit_symm p d i j] at hbe'
    have hh : deficit p d j i ≤ ∑ l,deficit p d j l :=
      Finset.single_le_sum (fun l _ => deficit_nonneg p d hd hp j l) (Finset.mem_univ i)
    have he := face_deficit_partition p d j
    change _ = E at he
    linarith only [hh,he,hbe']

#print axioms support_weight_pair_bound
#print axioms opposite_face_lower_bounds
end
end OSP.PalCircumcontact
