import BorsukSevenChartWidth
open scoped BigOperators
namespace OSP.Borsuk
open BorsukSevenWidthCorners (a v s ell)

theorem seven_chart_envelopes {w D e : Fin 6 → ℝ} {q w0 E h u : ℝ}
    (hq : 0 < q) (hw : ∀ j, q ≤ w j)
    (hW : (∑ j, w j) = 1-w0) (hmax : (1-q)/6 ≤ w0)
    (hE : E ≤ ell) (hD : ∀ j, 0 ≤ D j)
    (hRow : ∑ j, w j * D j = E-w0)
    (hh : 0 ≤ h) (hh1 : h ≤ 784/1000) (hu : 0 ≤ u)
    (he : ∀ j, 0 ≤ e j)
    (hbal : ∑ j, w j * (-u - h*D j + e j) = 0) :
    (∑ j, h*D j) ≤ v (1/q) ∧ (∑ j, e j) ≤ s (1/q) u := by
  have hR0 : 0 ≤ E-w0 := by
    rw [←hRow]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hq.le.trans (hw j)) (hD j)
  have hsv : q * v (1/q) = (784/1000)*(q/6 - (1/6-ell)) := by
    unfold v
    field_simp [hq.ne']
    <;> ring
  have hsa : q * a (1/q) = (5+q)/6 := by
    unfold a
    field_simp [hq.ne']
    <;> ring
  have hv : h*(E-w0) ≤ q*v (1/q) := by
    rw [hsv]
    calc
      _ ≤ (784/1000)*(E-w0) := mul_le_mul_of_nonneg_right hh1 hR0
      _ ≤ _ := by linarith only [hmax,hE]
  have hsumD : q*(∑ j, h*D j) ≤ h*(E-w0) := by
    rw [←hRow]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ = (q*D j)*h := by ring
      _ ≤ (w j*D j)*h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw j) (hD j)) hh
      _ = _ := by ring
  have baux : (∑ j, w j * (-u - h*D j + e j)) =
      -u*(1-w0)-h*(E-w0)+(∑ j,w j*e j) := by
    calc
      _ = ∑ j, ((-u)*w j - h*(w j*D j)+w j*e j) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hW, hRow]
  have hsumE : q*(∑ j, e j) ≤ ∑ j, w j*e j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (he j)
  have hbU : (1-w0)*u ≤ ((5+q)/6)*u :=
    mul_le_mul_of_nonneg_right (by linarith only [hmax]) hu
  have hs : q*s (1/q) u = ((5+q)/6)*u + q*v (1/q) := by
    unfold s
    linear_combination u*hsa
  constructor
  · exact le_of_mul_le_mul_left (hsumD.trans hv) hq
  · apply le_of_mul_le_mul_left _ hq
    rw [hs]
    linarith only [baux,hbal,hsumE,hbU,hv]

#print axioms seven_chart_envelopes
end OSP.Borsuk
