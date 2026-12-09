import BorsukEightContactBand

open scoped BigOperators
namespace OSP.Borsuk

theorem eight_centered_projected_width {r : ℝ} {p : Fin 8 → Fin 7 → ℝ}
    {w b : Fin 8 → ℝ} {z : Fin 7 → ℝ} {i : Fin 8}
    (hw : ∀ j,0≤w j) (hW : ∑ j,w j=1) (hc : ∀ k,∑ j,w j*p j k=0)
    (hp : ∀ j,energy (p j)=r^2) (hDist : ∀ j k,sqDistance (p j) (p k)≤1)
    (hmin : ∀ j,w i≤w j) (hmax : ∀ j,w j≤w 0)
    (hL : 1/8≤1-2*r^2) (hH : 1-2*r^2≤1081/8000)
    (hz : z=(fun k=>∑ j,b j*p j k)) (bbar : ℝ) :
    let ℓ := 1-2*r^2
    let q := w i
    let q₂ := max q (1-q-6*w 0)
    (1-Real.sqrt ((ℓ/q-1)*(ℓ/q₂-1)))*energy z ≤
      2*energy (fun j => coordinatesDot z (p j)-bbar) := by
  classical
  let ℓ := 1-2*r^2
  let q := w i
  let v := max q (1-q-6*w 0)
  let D (j k : Fin 8) := if j=k then 0 else 1-sqDistance (p j) (p k)
  have hd (j k : Fin 8) : 0≤D j k := by
    by_cases h:j=k
    · simp [D,h]
    · simpa [D,h] using sub_nonneg.mpr (hDist j k)
  have hdiag (j : Fin 8) : D j j=0 := by simp [D]
  have hsym (j k : Fin 8) : D j k=D k j := by
    have h : sqDistance (p j) (p k)=sqDistance (p k) (p j) := by
      unfold sqDistance
      exact Finset.sum_congr rfl fun _ _=>by ring
    by_cases hh:j=k
    · subst k; rfl
    · simp [D,hh,Ne.symm hh,h]
  have hrows : ∀ j,w j+(∑ k,D j k*w k)=ℓ := eight_contact_weight_rows hW hc hp
  have hq : 171/2000<q := eight_contact_weight_lower hw hW hmin hd hdiag hsym hrows hL hH
  have hwpos (j : Fin 8) : 0<w j := (by linarith only [hq] : 0<q).trans_le (hmin j)
  have hq0 : 0<q := hwpos i
  have hv0 : 0<v := hq0.trans_le (le_max_left _ _)
  have hwL (j : Fin 8) : w j≤ℓ := le_of_add_le_of_nonneg_left (hrows j).le
    (Finset.sum_nonneg fun k _=>mul_nonneg (hd j k) (hw k))
  have hv (j : Fin 8) (hj : j≠i) : v≤w j := by
    apply max_le (hmin j)
    exact eight_second_weight (Ne.symm hj) hW hmax
  have hvL : v≤ℓ := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (hv j hj).trans (hwL j)
  let A := ℓ/q-1
  let B := ℓ/v-1
  have hA : 0≤A := sub_nonneg.mpr ((le_div_iff₀ hq0).2 (by simpa using hwL i))
  have hB : 0≤B := sub_nonneg.mpr ((le_div_iff₀ hv0).2 (by simpa using hvL))
  have hA1 : A<1 := by
    have hh : ℓ/q<2 := (div_lt_iff₀ hq0).2 (by linarith only [hH,hq])
    dsimp [A]
    linarith only [hh]
  have hBA : B≤A := by
    dsimp [A,B]
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (hq0.le.trans (hwL i)) hq0 (le_max_left _ _)
  have hU1 : A*B<1 := by
    have hh := mul_le_mul_of_nonneg_left hBA hA
    have ht : A*A<1*1 := by
      have ht := mul_pos (sub_pos.mpr hA1) (show 0<1+A by linarith only [hA])
      nlinarith only [ht]
    linarith only [hh,ht]
  let ratio (j : Fin 8) := ℓ/(w j)-1
  have hra (j : Fin 8) : 0≤ratio j :=
    sub_nonneg.mpr ((le_div_iff₀ (hwpos j)).2 (by simpa using hwL j))
  have hrA (j : Fin 8) : ratio j≤A := by
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (hq0.le.trans (hwL i)) hq0 (hmin j)
  have hrB (j : Fin 8) (hj : j≠i) : ratio j≤B := by
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (hq0.le.trans (hwL i)) hv0 (hv j hj)
  have hprod (j k : Fin 8) (hjk : j≠k) : ratio j*ratio k≤A*B := by
    by_cases hj : j=i
    · have hk : k≠i := by intro h; exact hjk (hj.trans h.symm)
      exact mul_le_mul (hrA j) (hrB k hk) (hra k) hA
    · rw [mul_comm (ratio j)]
      exact mul_le_mul (hrA k) (hrB j hj) (hra j) hA
  have hRow (j : Fin 8) : (∑ k,D j k*w k)=ratio j*w j := by
    have hh := hrows j
    dsimp [ratio]
    field_simp [(hwpos j).ne']
    linarith only [hh]
  have hg (j k : Fin 8) : 2*coordinatesDot (p j) (p k)=2*r^2-1+(if j=k then 1 else 0)+D j k := by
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
  let a (j : Fin 8) := b j-total*w j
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
  exact hh

#print axioms eight_centered_projected_width
end OSP.Borsuk
