import GaussianFinite
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Complex.Basic
namespace OSP.GaussianArc
noncomputable section
local notation "G" => GaussianInt
local notation "ι" => GaussianInt.toComplex
def absG (z : G) : ℝ := ‖ι z‖

theorem absG_pos {z : G} (h : z ≠ 0) : 0 < absG z :=
  norm_pos_iff.mpr (fun h₀ => h (GaussianInt.toComplex_eq_zero.mp h₀))

theorem one_le_absG {z : G} (h : z ≠ 0) : 1 ≤ absG z := by
  have hZ : (1 : ℤ) ≤ z.norm := GaussianInt.norm_pos.mpr h
  have hR : (1 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hZ
  rw [GaussianInt.intCast_real_norm, ← Complex.sq_norm] at hR
  unfold absG
  change (1:ℝ) ≤ ‖(z:ℂ)‖
  nlinarith [norm_nonneg (z:ℂ)]

theorem absG_mul (x y : G) : absG (x*y) = absG x * absG y := by
  simp [absG]

theorem absG_dvd {x y : G} (h : x ∣ y) (hy : y ≠ 0) : absG x ≤ absG y := by
  obtain ⟨z,rfl⟩ := h
  rw [absG_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_absG (right_ne_zero_of_mul hy))

theorem gcd_ratio (z w : G) (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ g u v : G, g ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ IsCoprime u v ∧ z=g*u ∧ w=g*v := by
  let g := EuclideanDomain.gcd z w
  have hg : g ≠ 0 := fun h => hz (by
    have hd := EuclideanDomain.gcd_dvd_left z w
    change g ∣ z at hd
    simpa [h] using hd)
  obtain ⟨u,hu⟩ := EuclideanDomain.gcd_dvd_left z w
  obtain ⟨v,hv⟩ := EuclideanDomain.gcd_dvd_right z w
  change z = g*u at hu
  change w = g*v at hv
  refine ⟨g,u,v,hg,?_,?_,?_,hu,hv⟩
  · intro h; exact hz (by simp [hu,h])
  · intro h; exact hw (by simp [hv,h])
  · refine ⟨EuclideanDomain.gcdA z w,EuclideanDomain.gcdB z w,?_⟩
    apply mul_left_cancel₀ hg
    calc
      _ = z * EuclideanDomain.gcdA z w + w * EuclideanDomain.gcdB z w := by
        rw [hu,hv]; ring
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab z w).symm
      _ = _ := by ring

theorem same_norm_ratio {z w : G} {R η : ℝ}
    (hR : 0 < R) (hz : absG z = R) (hw : absG w = R) (hne : z ≠ w)
    (hshort : absG (z-w) ≤ R^(1-η)) :
    ∃ u v : G, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ IsCoprime u v ∧
      u ∣ z ∧ v ∣ w ∧ ι u / ι v = ι z / ι w ∧
      absG u = absG v ∧ Real.log (absG v) ≤ Real.log R ∧
      Real.log (absG (u-v)) ≤ Real.log (absG v) - η*Real.log R := by
  have hz₀ : z ≠ 0 := by intro He; simp [He,absG] at hz; linarith
  have hw₀ : w ≠ 0 := by intro He; simp [He,absG] at hw; linarith
  obtain ⟨g,u,v,hg,hu,hv,hcop,heZ,heW⟩ := gcd_ratio z w hz₀ hw₀
  have huv : u ≠ v := by intro he; exact hne (by rw [heZ,heW,he])
  have hgpos := absG_pos hg
  have hdiff := absG_pos (sub_ne_zero.mpr huv)
  have hV := absG_pos hv
  have hgU : absG g * absG u = R := by rw [← absG_mul,← heZ,hz]
  have hgV : absG g * absG v = R := by rw [← absG_mul,← heW,hw]
  have huvabs : absG u = absG v := mul_left_cancel₀ hgpos.ne' (hgU.trans hgV.symm)
  have hhu : u ∣ z := ⟨g, by rw [heZ,mul_comm]⟩
  have hhv : v ∣ w := ⟨g, by rw [heW,mul_comm]⟩
  have hRpow : Real.log (R^(1-η)) = (1-η)*Real.log R := Real.log_rpow hR _
  have hgap : Real.log (absG g) + Real.log (absG (u-v)) ≤ (1-η)*Real.log R := by
    have hh := Real.log_le_log (mul_pos hgpos hdiff) (show absG g * absG (u-v) ≤ R^(1-η) by
      rwa [← absG_mul, mul_sub, ← heZ, ← heW])
    rwa [Real.log_mul hgpos.ne' hdiff.ne', hRpow] at hh
  have hlog : Real.log (absG g) + Real.log (absG v) = Real.log R := by
    rw [← Real.log_mul hgpos.ne' hV.ne',hgV]
  refine ⟨u,v,hu,hv,huv,hcop,hhu,hhv,?_,huvabs,?_,by linarith⟩
  · have hg' : ι g ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hg
    rw [heZ, heW, map_mul, map_mul, mul_div_mul_left _ _ hg']
  · exact Real.log_le_log hV (hw ▸ absG_dvd hhv hw₀)

theorem divides_norm_cast {z : G} : z ∣ (z.norm : G) := by
  exact ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩

#print axioms gcd_ratio
end
end OSP.GaussianArc
