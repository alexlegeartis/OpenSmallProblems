import BorsukSevenWidthAssembly
import BorsukSevenGramWidth

open scoped BigOperators

namespace OSP.Borsuk
open BorsukSevenWidthCorners (v s ell)
open BorsukSevenWidthSimplex (centeredEnergy)

theorem seven_chart_width {r S u : ℝ} {p : Fin 7 → Fin 7 → ℝ}
    {w x b : Fin 7 → ℝ} {i : Fin 7} {d e : Fin 6 → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hW : ∑ j, w j = 1)
    (hcent : ∀ k, (∑ j, w j * p j k) = 0)
    (hp : ∀ j, energy (p j) = r^2) (hDist : ∀ j k, sqDistance (p j) (p k) ≤ 1)
    (hmin : ∀ j, w i ≤ w j) (hlo : 1/7 ≤ 1-2*r^2) (hhi : 1-2*r^2 ≤ 381/2500)
    (hq : 571/5000 ≤ w i) (hx : x = fun k => ∑ j, b j * p j k)
    (hS : 0 < S) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 549/10000)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, 0 ≤ e j)
    (hdS : ∑ j, d j ≤ v (1/w i)) (heS : ∑ j, e j ≤ s (1/w i) u)
    (hb0 : coordinatesDot x (p 0) = 0)
    (hb : ∀ j : Fin 6, coordinatesDot x (p j.succ) = S * (-u - d j + e j)) :
    energy x < (715/1000)^2 * S^2 := by
  let q := w i
  let t := 1/q
  have hqp : 0 < q := by dsimp [q]; linarith only [hq]
  have ht₀ : 7 ≤ t := by
    apply (le_div_iff₀ hqp).mpr
    have hsum : (∑ j : Fin 7, q) ≤ ∑ j, w j := Finset.sum_le_sum fun j _ => hmin j
    simpa [hW, nsmul_eq_mul] using hsum
  have ht₁ : t ≤ 5000/571 := by
    apply (div_le_iff₀ hqp).mpr
    dsimp [q]
    linarith only [hq]
  let z : Fin 7 → ℝ := Fin.cases 0 (fun j => -u - d j + e j)
  have hz : (fun j => coordinatesDot x (p j)) = fun j => S * z j := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [z] using hb0
    · simpa [z] using hb k
  have hW' := seven_centered_gram_width (i := i) hw hW hcent hp hDist hmin hlo hhi hx
  dsimp only at hW'
  have hz' (j : Fin 7) := congrFun hz j
  simp_rw [hz'] at hW'
  have hscale : energy (fun j : Fin 7 => S*z j - (∑ j, S*z j)/7) =
      S^2 * centeredEnergy z := by
    simp only [energy, centeredEnergy, Fintype.card_fin, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hscale] at hW'
  have hC := BorsukSevenWidthAssembly.centered_width ht₀ ht₁ hu₀ hu₁ hd he hdS heS
  change 2 * centeredEnergy z < (715/1000)^2 * (2-ell*t) at hC
  have hC' := mul_lt_mul_of_pos_right hC (sq_pos_of_pos hS)
  have heq : ell*t = (381/2500)/(w i) := by simp [ell,t,q,div_eq_mul_inv]
  have hcomp : 2-ell*t ≤ 2-(1-2*r^2)/(w i) := by
    rw [heq]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hhi hqp.le) _
  have hpos : 0 < 2-(1-2*r^2)/(w i) := by
    have hdv : (1-2*r^2)/(w i) < 2 := by
      apply (div_lt_iff₀ hqp).mpr
      linarith only [hhi,hq]
    linarith only [hdv]
  have hbound := mul_le_mul_of_nonneg_right hcomp (show 0 ≤ (715/1000 : ℝ)^2*S^2 by positivity)
  have hfinal : (2-(1-2*r^2)/(w i))*energy x <
      (2-(1-2*r^2)/(w i))*((715/1000)^2*S^2) := by
    linarith only [hW',hC',hbound]
  exact lt_of_mul_lt_mul_left hfinal hpos.le

#print axioms seven_chart_width
end OSP.Borsuk
