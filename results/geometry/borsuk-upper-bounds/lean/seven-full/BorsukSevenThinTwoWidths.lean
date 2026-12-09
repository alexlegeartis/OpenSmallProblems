import BorsukSevenThinWeightRows
import BorsukGramContactSecond

open scoped BigOperators
namespace OSP.Borsuk

theorem seven_thin_two_widths {r : ℝ} {p : Fin 7 → Fin 7 → ℝ}
    {w b : Fin 7 → ℝ} {z : Fin 7 → ℝ} {i : Fin 7} {v : ℝ}
    (hwpos : ∀ j,0<w j) (hW : ∑ j,w j=1) (hc : ∀ k,∑ j,w j*p j k=0)
    (hp : ∀ j,energy (p j)=r^2) (hDist : ∀ j k,sqDistance (p j) (p k)≤1)
    (hmin : ∀ j,w i≤w j) (hv0 : 0<v) (hv : ∀ j,j≠i → v≤w j)
    (hU1 : ((1-2*r^2)/(w i)-1)*((1-2*r^2)/v-1)<1)
    (hz : z=(fun k=>∑ j,b j*p j k)) (bbar : ℝ) :
    let ℓ := 1-2*r^2
    let q := w i
    let τ₂ := (ℓ/q-1)*(ℓ/v-1)
    let D (j k : Fin 7) := if j=k then 0 else 1-sqDistance (p j) (p k)
    let b' (j : Fin 7) := coordinatesDot z (p j)
    ((1-Real.sqrt τ₂)*energy z ≤ 2*energy (fun j => b' j-bbar)) ∧
    energy z ≤ 2*((1+τ₂/(1-Real.sqrt τ₂))*energy b'-∑ j,∑ k,D j k*(b' j*b' k)) := by
  classical
  let ℓ := 1-2*r^2
  let q := w i
  let D (j k : Fin 7) := if j=k then 0 else 1-sqDistance (p j) (p k)
  have hd (j k : Fin 7) : 0≤D j k := by
    by_cases h:j=k
    · simp [D,h]
    · simpa [D,h] using sub_nonneg.mpr (hDist j k)
  have hdiag (j : Fin 7) : D j j=0 := by simp [D]
  have hsym (j k : Fin 7) : D j k=D k j := by
    have h : sqDistance (p j) (p k)=sqDistance (p k) (p j) := by
      unfold sqDistance
      exact Finset.sum_congr rfl fun _ _=>by ring
    by_cases hh:j=k
    · subst k; rfl
    · simp [D,hh,Ne.symm hh,h]
  have hrows : ∀ j,w j+(∑ k,D j k*w k)=ℓ := seven_contact_weight_rows hW hc hp
  have hq0 : 0<q := hwpos i
  have hwL (j : Fin 7) : w j≤ℓ := le_of_add_le_of_nonneg_left (hrows j).le
    (Finset.sum_nonneg fun k _=>mul_nonneg (hd j k) (hwpos k).le)
  have hvL : v≤ℓ := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (hv j hj).trans (hwL j)
  let A := ℓ/q-1
  let B := ℓ/v-1
  have hA : 0≤A := sub_nonneg.mpr ((le_div_iff₀ hq0).2 (by simpa using hwL i))
  have hB : 0≤B := sub_nonneg.mpr ((le_div_iff₀ hv0).2 (by simpa using hvL))
  let ratio (j : Fin 7) := ℓ/(w j)-1
  have hra (j : Fin 7) : 0≤ratio j :=
    sub_nonneg.mpr ((le_div_iff₀ (hwpos j)).2 (by simpa using hwL j))
  have hrA (j : Fin 7) : ratio j≤A := by
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (hq0.le.trans (hwL i)) hq0 (hmin j)
  have hrB (j : Fin 7) (hj : j≠i) : ratio j≤B := by
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (hq0.le.trans (hwL i)) hv0 (hv j hj)
  have hprod (j k : Fin 7) (hjk : j≠k) : ratio j*ratio k≤A*B := by
    by_cases hj : j=i
    · have hk : k≠i := by intro h; exact hjk (hj.trans h.symm)
      exact mul_le_mul (hrA j) (hrB k hk) (hra k) hA
    · rw [mul_comm (ratio j)]
      exact mul_le_mul (hrA k) (hrB j hj) (hra j) hA
  have hRow (j : Fin 7) : (∑ k,D j k*w k)=ratio j*w j := by
    have hh := hrows j
    dsimp [ratio]
    field_simp [(hwpos j).ne']
    linarith only [hh]
  have hg (j k : Fin 7) : 2*coordinatesDot (p j) (p k)=2*r^2-1+(if j=k then 1 else 0)+D j k := by
    have h := sqDistance_split (p j) (p k)
    rw [hp,hp] at h
    by_cases h':j=k
    · subst k
      have h₀ : sqDistance (p j) (p j)=0 := by simp [sqDistance]
      simp only [if_true,D,h₀,add_zero] at *
      linarith only [h]
    · simp only [h',if_false,D,add_zero]
      linarith only [h]
  let total := ∑ j,b j
  let a (j : Fin 7) := b j-total*w j
  have ha : (∑ j,a j)=0 := by
    simp only [a,Finset.sum_sub_distrib,←Finset.mul_sum,hW,mul_one,total,sub_self]
  have hz' : (fun k=>∑ j,a j*p j k)=z := by
    funext k
    conv_rhs => rw [hz]
    calc
      _ = ∑ j,(b j*p j k-total*(w j*p j k)) := Finset.sum_congr rfl fun _ _=>by dsimp [a];ring
      _ = _ := by rw [Finset.sum_sub_distrib,←Finset.mul_sum,hc,mul_zero,sub_zero]
  have hh := projected_width_two_rows hwpos hd hsym hdiag (mul_nonneg hA hB) hU1 hra hRow hprod hg ha bbar
  dsimp only at hh
  rw [hz'] at hh
  have hh' := projected_width_inverse_two_rows hwpos hd hsym hdiag (mul_nonneg hA hB) hU1 hra hRow hprod hg ha
  dsimp only at hh'
  rw [hz'] at hh'
  exact ⟨hh,hh'⟩

#print axioms seven_thin_two_widths
end OSP.Borsuk
