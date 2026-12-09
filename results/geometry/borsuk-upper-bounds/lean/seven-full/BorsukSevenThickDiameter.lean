import BorsukSevenThickChart
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem tied_inner_diameter_squared
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w a : E) {Y M : ℝ} (hm : 0<M) (hy : 0≤Y)
    (hv : ‖v‖≤Y) (hw : ‖w‖≤Y) (ha : ‖a‖≤M)
    (hva : ⟪v,a⟫=1) (hwa : ⟪w,a⟫=1) :
    ‖v-w‖^2 ≤ 4*(Y^2-(1/M)^2) := by
  have h := real_inner_le_norm (v+w) a
  rw [inner_add_left,hva,hwa] at h
  have hM := h.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hL : 2/M≤‖v+w‖ := (div_le_iff₀ hm).2 (by linarith only [hM])
  have hL₂ := (sq_le_sq₀ (by positivity : 0≤2/M) (norm_nonneg _)).2 hL
  have hv₂ := (sq_le_sq₀ (norm_nonneg _) hy).2 hv
  have hw₂ := (sq_le_sq₀ (norm_nonneg _) hy).2 hw
  have ha' := norm_add_sq_real v w
  have hs' := norm_sub_sq_real v w
  have hm₂ : (2/M)^2=4*(1/M)^2 := by ring
  rw [hm₂] at hL₂
  linarith only [hL₂,hv₂,hw₂,ha',hs']

theorem thick_support_horizontal_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (Y : ι → E) (l m : ι → ℝ) (y₀ X Z : E)
    {A B L M R : ℝ}
    (hL : ‖y₀‖≤L) (hM : 0≤M) (hR : 0≤R)
    (hl : ∀ j,0≤l j) (hm : ∀ j,0≤m j) (hlM : ∑ j,l j≤M) (hmM : ∑ j,m j≤M)
    (hY : ∀ j,‖Y j‖≤R) (hYY : ∀ j k,‖Y j-Y k‖≤R)
    (hx : X= -A • y₀ - ∑ j,l j • Y j)
    (hz : Z= -B • y₀ - ∑ j,m j • Y j) :
    ‖X-Z‖≤|A-B| * L+M*R := by
  have heq : X-Z=(B-A) • y₀+((∑ j,m j • Y j)-(∑ j,l j • Y j)) := by
    rw [hx,hz,sub_smul]
    simp only [neg_smul]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (abs_nonneg _))
    (padded_convex_combination_distance Y m l hM hR hm hl hmM hlM hY hYY)

#print axioms tied_inner_diameter_squared
#print axioms thick_support_horizontal_bound
end OSP.Borsuk
