import BorsukEightHighChartWidth
import BorsukEightHighCutoffs

open scoped BigOperators
namespace OSP.Borsuk


theorem eight_balance_dot {w : Fin 8 → ℝ} {p : Fin 8 → Fin 7 → ℝ}
    (hc : ∀ k, (∑ i,w i*p i k)=0) (z : Fin 7 → ℝ) :
    ∑ i,w i*coordinatesDot z (p i) = 0 := by
  rw [← general_gram_dot_combination]
  unfold coordinatesDot
  simp [hc]

theorem eight_lens_dot_lower {p : Fin 8 → Fin 7 → ℝ} {x z e : Fin 7 → ℝ}
    {r α ξ : ℝ} (hr : 0 < r)
    (hp : ∀ i, energy (p i)=r^2)
    (hx : ∀ k, x k = α/r*p 0 k+ξ*e k+z k)
    (he : ∀ j, coordinatesDot e (p j)=0)
    (hDist : ∀ j, sqDistance x (p j)≤1)
    (j : Fin 7) :
    -(1-energy x-r^2)/2 + α*(1-2*r^2)/(2*r) -
      α*(1-sqDistance (p 0) (p j.succ))/(2*r) ≤ coordinatesDot z (p j.succ) := by
  have hxDot : coordinatesDot x (p j.succ) =
      α/r*coordinatesDot (p 0) (p j.succ)+coordinatesDot z (p j.succ) := by
    unfold coordinatesDot
    calc
      _ = ∑ k, (α/r*(p 0 k*p j.succ k)+ξ*(e k*p j.succ k)+z k*p j.succ k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hx k]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          show (∑ k, e k*p j.succ k)=0 from he j.succ, mul_zero, add_zero]
  have h1 := sqDistance_split x (p j.succ)
  rw [hp,hxDot] at h1
  have h2 := sqDistance_split (p 0) (p j.succ)
  rw [hp,hp] at h2
  have hb := hDist j.succ
  have hc : α/r * coordinatesDot (p 0) (p j.succ) =
      -(α*(1-2*r^2)/(2*r)) + α*(1-sqDistance (p 0) (p j.succ))/(2*r) := by
    field_simp [hr.ne']
    linear_combination α*h2
  rw [hc] at h1
  linarith only [h1,hb]

theorem eight_lens_width {r S u h α ξ : ℝ} {p : Fin 8 → Fin 7 → ℝ}
    {w b : Fin 8 → ℝ} {x z e : Fin 7 → ℝ} {i : Fin 8}
    (hr : 0 < r) (hS : 0 < S)
    (hw : ∀ j, 0 ≤ w j) (hW : ∑ j,w j = 1)
    (hc : ∀ k, (∑ j,w j*p j k) = 0)
    (hp : ∀ j, energy (p j)=r^2)
    (hDist : ∀ j k, sqDistance (p j) (p k)≤1)
    (hxDist : ∀ j, sqDistance x (p j)≤1)
    (hmin : ∀ j, w i≤w j) (hmax : ∀ j, w j≤w 0)
    (hlo : 1/8 ≤ 1-2*r^2) (hhi : 1-2*r^2 ≤ 1081/8000)
    (hq : 0 < w i)
    (hx : ∀ k, x k = α/r*p 0 k + ξ*e k + z k)
    (he : ∀ j, coordinatesDot e (p j)=0)
    (hz : z=(fun k => ∑ j,b j*p j k))
    (hz0 : coordinatesDot z (p 0)=0)
    (hu : S*u = (1-energy x-r^2)/2 - α*(1-2*r^2)/(2*r))
    (hh : S*h = α/(2*r)) (hh0 : 0≤h) (hh1 : h≤708/1000)
    (hu0 : 0≤u) (hu1 : u≤557/10000) :
    energy z < S^2 := by
  let D (j : Fin 7) := 1-sqDistance (p 0) (p j.succ)
  let d (j : Fin 7) := h*D j
  let f (j : Fin 7) := coordinatesDot z (p j.succ)/S + u + d j
  have hD (j : Fin 7) : 0≤D j := sub_nonneg.mpr (hDist 0 j.succ)
  have hd (j : Fin 7) : 0≤d j := mul_nonneg hh0 (hD j)
  have hchart (j : Fin 7) : coordinatesDot z (p j.succ) = S*(-u-d j+f j) := by
    dsimp [f]
    field_simp [hS.ne']
    <;> ring
  have hf (j : Fin 7) : 0≤f j := by
    have hj := eight_lens_dot_lower hr hp hx he hxDist j
    have hj' : -S*u-S*d j ≤ coordinatesDot z (p j.succ) := by
      have hh' : S*d j = α*(1-sqDistance (p 0) (p j.succ))/(2*r) := by
        change S*(h*D j) = _
        rw [← mul_assoc, hh]
        dsimp [D]
        ring
      rw [neg_mul,hu,hh']
      linarith only [hj]
    rw [hchart] at hj'
    have hs : 0≤S*f j := by linarith only [hj']
    exact nonneg_of_mul_nonneg_right hs hS
  have hRow := eight_contact_weight_rows hW hc hp 0
  rw [Fin.sum_univ_succ] at hRow
  have hR : (∑ j : Fin 7,w j.succ * D j) = 1-2*r^2-w 0 := by
    have hhR : (∑ j : Fin 7,(if (0:Fin 8)=j.succ then 0 else 1-sqDistance (p 0) (p j.succ))*w j.succ)
        = ∑ j : Fin 7,w j.succ*D j := by
      exact Finset.sum_congr rfl fun j _ => by simp [D,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j),mul_comm]
    rw [hhR] at hRow
    simp only [if_true,zero_mul,zero_add] at hRow
    linarith only [hRow]
  have hW' : ∑ j : Fin 7,w j.succ = 1-w 0 := by
    rw [Fin.sum_univ_succ] at hW
    linarith only [hW]
  have H := eight_balance_dot hc z
  rw [Fin.sum_univ_succ,hz0,mul_zero,zero_add] at H
  have H' : S*(∑ j : Fin 7,w j.succ*(-u-h*D j+f j))=0 := by
    rw [Finset.mul_sum,←H]
    exact Finset.sum_congr rfl fun j _ => by rw [hchart]; dsimp [d]; ring
  have H0 := (mul_eq_zero.mp H').resolve_left hS.ne'
  have hR0 : 0 ≤ 1-2*r^2-w 0 := by
    rw [←hR]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j.succ) (hD j)
  have hV : h*(1-2*r^2-w 0) ≤ (708/1000)*(1-2*r^2-w 0) :=
    mul_le_mul_of_nonneg_right hh1 hR0
  have hsumD : w i*(∑ j,d j) ≤ h*(1-2*r^2-w 0) := by
    rw [←hR]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hm := mul_le_mul_of_nonneg_right (hmin j.succ) (hd j)
    dsimp [d] at hm ⊢
    convert hm using 1 <;> ring
  have baux : (∑ j : Fin 7, w j.succ * (-u - h*D j + f j)) =
      -u*(1-w 0)-h*(1-2*r^2-w 0)+(∑ j : Fin 7,w j.succ*f j) := by
    calc
      _ = ∑ j : Fin 7, ((-u)*w j.succ - h*(w j.succ*D j)+w j.succ*f j) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hW', hR]
  have heSum : w i*(∑ j,f j) ≤ ∑ j : Fin 7,w j.succ*f j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmin j.succ) (hf j)
  have hds : (∑ j,d j) ≤ (708/1000)*(1-2*r^2-w 0)/(w i) :=
    (le_div_iff₀ hq).2 (by simpa [mul_comm] using hsumD.trans hV)
  have hes : (∑ j,f j) ≤ (1-w 0)/(w i)*u+(708/1000)*(1-2*r^2-w 0)/(w i) := by
    have hh : ((1-w 0)/(w i)*u+(708/1000)*(1-2*r^2-w 0)/(w i))*(w i) =
        (1-w 0)*u+(708/1000)*(1-2*r^2-w 0) := by field_simp [hq.ne']
    apply le_of_mul_le_mul_right _ hq
    rw [hh, mul_comm (∑ j,f j)]
    linarith only [heSum,baux,H0,hV]
  exact eight_high_chart_width hw hW hc hp hDist hmin hmax hlo hhi hz hS hu0 hu1
    hd hf hds hes hz0 hchart

#print axioms eight_lens_width
end OSP.Borsuk
