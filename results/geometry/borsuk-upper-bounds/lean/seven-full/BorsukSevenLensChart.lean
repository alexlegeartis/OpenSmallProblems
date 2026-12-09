import BorsukSevenChartEnvelopes

open scoped BigOperators
namespace OSP.Borsuk
open BorsukSevenWidthCorners (s v ell)

theorem seven_balance_dot {w : Fin 7 → ℝ} {p : Fin 7 → Fin 7 → ℝ}
    (hc : ∀ k, (∑ i,w i*p i k)=0) (z : Fin 7 → ℝ) :
    ∑ i,w i*coordinatesDot z (p i) = 0 := by
  rw [← seven_dot_combination]
  unfold coordinatesDot
  simp [hc]

theorem seven_pole_max_from_min {w : Fin 7 → ℝ} {i : Fin 7}
    (hW : ∑ j, w j = 1) (hmax : ∀ j, w j ≤ w 0) :
    (1-w i)/6 ≤ w 0 := by
  classical
  have he : (∑ j ∈ (Finset.univ : Finset (Fin 7)).erase i, w j) + w i = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i),hW]
  have hb : (∑ j ∈ (Finset.univ : Finset (Fin 7)).erase i, w j) ≤ 6*w 0 := by
    calc
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 7)).erase i, w 0 :=
        Finset.sum_le_sum fun j _ => hmax j
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        norm_num
  linarith only [he,hb]

theorem seven_lens_dot_lower {p : Fin 7 → Fin 7 → ℝ} {x z e : Fin 7 → ℝ}
    {r α ξ : ℝ} (hr : 0 < r)
    (hp : ∀ i, energy (p i)=r^2)
    (hx : ∀ k, x k = α/r*p 0 k+ξ*e k+z k)
    (he : ∀ j, coordinatesDot e (p j)=0)
    (hDist : ∀ j, sqDistance x (p j)≤1)
    (j : Fin 6) :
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

theorem seven_lens_width {r S u h α ξ : ℝ} {p : Fin 7 → Fin 7 → ℝ}
    {w x z e b : Fin 7 → ℝ} {i : Fin 7}
    (hr : 0 < r) (hS : 0 < S)
    (hw : ∀ j, 0 ≤ w j) (hW : ∑ j,w j = 1)
    (hc : ∀ k, (∑ j,w j*p j k) = 0)
    (hp : ∀ j, energy (p j)=r^2)
    (hDist : ∀ j k, sqDistance (p j) (p k)≤1)
    (hxDist : ∀ j, sqDistance x (p j)≤1)
    (hmin : ∀ j, w i≤w j) (hmax : ∀ j, w j≤w 0)
    (hlo : 1/7 ≤ 1-2*r^2) (hhi : 1-2*r^2 ≤ 381/2500)
    (hq : 571/5000 ≤ w i)
    (hx : ∀ k, x k = α/r*p 0 k + ξ*e k + z k)
    (he : ∀ j, coordinatesDot e (p j)=0)
    (hz : z=(fun k => ∑ j,b j*p j k))
    (hz0 : coordinatesDot z (p 0)=0)
    (hu : S*u = (1-energy x-r^2)/2 - α*(1-2*r^2)/(2*r))
    (hh : S*h = α/(2*r)) (hh0 : 0≤h) (hh1 : h≤784/1000)
    (hu0 : 0≤u) (hu1 : u≤549/10000) :
    energy z < (715/1000)^2*S^2 := by
  let D (j : Fin 6) := 1-sqDistance (p 0) (p j.succ)
  let d (j : Fin 6) := h*D j
  let f (j : Fin 6) := coordinatesDot z (p j.succ)/S + u + d j
  have hD (j : Fin 6) : 0≤D j := sub_nonneg.mpr (hDist 0 j.succ)
  have hd (j : Fin 6) : 0≤d j := mul_nonneg hh0 (hD j)
  have hchart (j : Fin 6) : coordinatesDot z (p j.succ) = S*(-u-d j+f j) := by
    dsimp [f]
    field_simp [hS.ne']
    <;> ring
  have hf (j : Fin 6) : 0≤f j := by
    have hj := seven_lens_dot_lower hr hp hx he hxDist j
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
  have hRow := seven_contact_weight_rows hW hc hp 0
  rw [Fin.sum_univ_succ] at hRow
  have hR : (∑ j : Fin 6,w j.succ * D j) = 1-2*r^2-w 0 := by
    have hhR : (∑ j : Fin 6,(if (0:Fin 7)=j.succ then 0 else 1-sqDistance (p 0) (p j.succ))*w j.succ)
        = ∑ j : Fin 6,w j.succ*D j := by
      exact Finset.sum_congr rfl fun j _ => by simp [D,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j),mul_comm]
    rw [hhR] at hRow
    simp only [if_true,zero_mul,zero_add] at hRow
    linarith only [hRow]
  have hW' : ∑ j : Fin 6,w j.succ = 1-w 0 := by
    rw [Fin.sum_univ_succ] at hW
    linarith only [hW]
  have H := seven_balance_dot hc z
  rw [Fin.sum_univ_succ,hz0,mul_zero,zero_add] at H
  have H' : S*(∑ j : Fin 6,w j.succ*(-u-h*D j+f j))=0 := by
    rw [Finset.mul_sum,←H]
    exact Finset.sum_congr rfl fun j _ => by rw [hchart]; dsimp [d]; ring
  have H0 := (mul_eq_zero.mp H').resolve_left hS.ne'
  have hqp : 0<w i := by linarith only [hq]
  have Henv := seven_chart_envelopes hqp (fun j : Fin 6 => hmin j.succ) hW'
    (seven_pole_max_from_min hW hmax) (show 1-2*r^2≤ell from hhi) hD hR hh0 hh1 hu0 hf H0
  exact seven_chart_width hw hW hc hp hDist hmin hlo hhi hq hz hS hu0 hu1 hd hf Henv.1 Henv.2 hz0 hchart

#print axioms seven_lens_width
#print axioms seven_pole_max_from_min
#print axioms seven_lens_dot_lower
end OSP.Borsuk
