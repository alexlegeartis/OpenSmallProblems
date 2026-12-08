import CSS53Triangle

namespace OSP.CSS53

/-- Two antipodal integral rays yield a cover using integer translates in a
possibly proper sublattice. The shorter ray is the horizontal period. -/
theorem antipodal_cover
    (K : Set Plane) (hK : Convex ℝ K) (u v : Plane)
    (hu : u ∈ planeLattice) (hv : v ∈ planeLattice)
    (hspan : ∀ x : Plane, ∃ a b : ℝ, x = a • u + b • v)
    (k w₀ w₁ w₂ w₃ : ℝ) (hk : 1 ≤ k)
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (h₀ : w₀ • u ∈ K) (h₁ : (-w₁*k) • u ∈ K)
    (h₂ : w₂ • v ∈ K) (h₃ : w₃ • ((k-1) • u - v) ∈ K) :
    ∀ x : Plane, ∃ z ∈ planeLattice, ∃ y ∈ K,
      x = z + (1/(w₀+w₁)+1/(w₂+w₃)) • y := by
  intro x
  obtain ⟨a,b,rfl⟩ := hspan x
  let A : ℝ := 1/(w₀+w₁)
  let B : ℝ := 1/(w₂+w₃)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : 0 < A+B := by positivity
  have heA : A*(w₀+w₁) = 1 := by dsimp [A]; field_simp
  have heB : B*(w₂+w₃) = 1 := by dsimp [B]; field_simp
  let n : ℤ := ⌊b+B*w₃⌋
  let l : ℝ := b+B*w₃-(n:ℝ)
  have hl₀ : 0 ≤ l := Int.fract_nonneg _
  have hl₁ : l ≤ 1 := (Int.fract_lt_one _).le
  let d : ℝ := B*((1-l)*w₃*(k-1))
  let m : ℤ := ⌊a-d+A*w₁*k⌋
  let r : ℝ := a-d+A*w₁*k-(m:ℝ)
  have hr₀ : 0 ≤ r := Int.fract_nonneg _
  have hr₁ : r ≤ 1 := (Int.fract_lt_one _).le
  let T : ℝ := A*(w₀+w₁*k)
  have hT : 1 ≤ T := by
    have hh := mul_nonneg (mul_nonneg hA.le hw₁.le) (sub_nonneg.mpr hk)
    dsimp [T]
    nlinarith only [heA,hh]
  let j : ℝ := r / T
  have hj₀ : 0 ≤ j := div_nonneg hr₀ (by dsimp [T]; positivity)
  have hj₁ : j ≤ 1 := (div_le_iff₀ (show 0<T by linarith)).2 (by linarith)
  have hjT : j*T = r := by dsimp [j]; field_simp
  let U : Plane := j • (w₀ • u) + (1-j) • ((-w₁*k) • u)
  let V : Plane := l • (w₂ • v) + (1-l) • (w₃ • ((k-1) • u - v))
  have hU : U ∈ K := hK h₀ h₁ hj₀ (sub_nonneg.mpr hj₁) (by ring)
  have hV : V ∈ K := hK h₂ h₃ hl₀ (sub_nonneg.mpr hl₁) (by ring)
  let z : Plane := (m:ℝ) • u + (n:ℝ) • v
  have hz : z ∈ planeLattice := by
    dsimp [z]
    simp only [Int.cast_smul_eq_zsmul]
    exact planeLattice.add_mem (planeLattice.zsmul_mem hu _) (planeLattice.zsmul_mem hv _)
  let y : Plane := (A/(A+B)) • U + (B/(A+B)) • V
  have hy : y ∈ K :=
    hK hU hV (div_nonneg hA.le hAB.le) (div_nonneg hB.le hAB.le) (by field_simp)
  have hscale : (A+B) • y = A • U+B • V := by
    have ha : (A+B)*(A/(A+B)) = A := by field_simp
    have hb : (A+B)*(B/(A+B)) = B := by field_simp
    simp [y,smul_add,smul_smul,ha,hb]
  have hUeq : A • U = (a-d-(m:ℝ)) • u := by
    change j*(A*(w₀+w₁*k)) = r at hjT
    have he : A*(j*w₀+(1-j)*(-w₁*k)) = a-d-(m:ℝ) := by
      dsimp [r] at hjT
      linear_combination hjT
    ext <;> simp [U, smul_eq_mul] <;> (first | linear_combination u.1 * he | linear_combination u.2 * he)
  have hVeq : B • V = d • u+(b-(n:ℝ)) • v := by
    have he : B*(l*w₂-(1-l)*w₃) = b-(n:ℝ) := by
      have hh : l = b+B*w₃-(n:ℝ) := rfl
      linear_combination l*heB+hh
    ext <;> simp [V,d,smul_eq_mul] <;> (first | linear_combination v.1 * he | linear_combination v.2 * he)
  refine ⟨z,hz,y,hy,?_⟩
  change _ = z+(A+B) • y
  rw [hscale,hUeq,hVeq]
  ext <;> simp [z,smul_eq_mul] <;> ring

#print axioms antipodal_cover
end OSP.CSS53
