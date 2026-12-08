import ChaosPrimitive
namespace OSP.Chaos
noncomputable section
open scoped Matrix

theorem eigenspace_one_dim {A : RM} {x lam : ℝ} (he : eigenAt A x lam)
    (hn : A 1 0 ≠ 0) (w : Fin 2 → ℝ) (hw : A *ᵥ w = lam • w) :
    w = w 1 • eu x := by
  have h₁ := congrFun hw 1
  have h₂ := (eigenAt_iff ..).1 he |>.2
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] at h₁
  have hprod : A 1 0 * (w 0 - w 1*x) = 0 := by
    linear_combination h₁ - w 1*h₂
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hn)
  funext j
  fin_cases j
  · change w 0 = w 1*x
    exact hh
  · change w 1 = w 1*1
    ring

theorem commutes_preserves_line {A B : RM} {x lam : ℝ} (hcomm : Commute A B)
    (he : eigenAt A x lam) (hn : A 1 0 ≠ 0) :
    ∃ v : ℝ, eigenAt B x v := by
  let w := B *ᵥ eu x
  have hw : A *ᵥ w = lam • w := by
    unfold w eigenAt at *
    rw [Matrix.mulVec_mulVec,hcomm.eq,← Matrix.mulVec_mulVec,he, Matrix.mulVec_smul]
  exact ⟨w 1,eigenspace_one_dim he hn w hw⟩

theorem power_root_eigen {D c b a : ℕ} (hp : Pell D c b) (hc : 0<c)
    (V : IM) (k : ℕ) (hPow : V^k=tMat c a ∨ V^k= -tMat c a) :
    ∃ l : ℝ, eigenAt (castMat V) (rootVal D c b a) l ∧ |l|^k=(unit D c b)^2 := by
  let A := castMat (tMat c a)
  let B := castMat V
  let x := rootVal D c b a
  let u := unit D c b
  have he : eigenAt A x (u^2) := tMat_eigen D c b a hp hc
  have hnon : A 1 0 ≠ 0 := by
    change (((2*(c:ℤ)^2):ℤ):ℝ) ≠ 0
    push_cast
    positivity
  have hh : B^k=A ∨ B^k= -A := by
    rcases hPow with h | h
    · left
      simpa only [map_pow] using congrArg castMat h
    · right
      simpa only [map_pow,map_neg] using congrArg castMat h
  have hcomm : Commute A B := by
    have hh' : Commute (B^k) B := (Commute.refl B).pow_left k
    rcases hh with h | h
    · rwa [h] at hh'
    · rw [h] at hh'
      have h' := hh'.eq
      rw [neg_mul,mul_neg,neg_inj] at h'
      exact h'
  obtain ⟨v,hv⟩ := commutes_preserves_line hcomm he hnon
  refine ⟨v,hv,?_⟩
  have hv' := eigen_pow B x v hv k
  have he' : v^k=u^2 ∨ v^k= -(u^2) := by
    rcases hh with h | h
    · left
      rw [h] at hv'
      exact eigen_val_eq hv' he
    · right
      rw [h] at hv'
      exact eigen_val_eq hv' (eigen_neg he)
  rw [← abs_pow]
  rcases he' with h | h
  · rw [h,abs_of_nonneg (sq_nonneg u)]
  · rw [h,abs_neg,abs_of_nonneg (sq_nonneg u)]

theorem root_abs_bounds {l u : ℝ} {k : ℕ} (hu : 1<u) (hk : 2≤k) (hpow : |l|^k=u^2) :
    1 < |l| ∧ |l|≤u := by
  have hgt : 1 < |l| := by
    by_contra! hh
    have := pow_le_one₀ (abs_nonneg l) hh (n := k)
    rw [hpow] at this
    nlinarith
  refine ⟨hgt,?_⟩
  by_contra! hl
  have hA : u^2 < |l|^2 := by
    rw [sq_lt_sq₀ (by linarith) (abs_nonneg l)]
    exact hl
  have hB : |l|^2 ≤ |l|^k := pow_le_pow_right₀ hgt.le hk
  linarith

theorem trace_abs_bound_from_eigen {D c b a : ℕ} (hp : Pell D c b)
    (V : IM) (hd : V.det=1) (l : ℝ)
    (he : eigenAt (castMat V) (rootVal D c b a) l)
    (h₀ : 1 < |l|) (h₁ : |l|≤unit D c b) :
    |(V.trace:ℝ)|≤2*c := by
  let u := unit D c b
  have ul : 1<u := lt_of_lt_of_le h₀ h₁
  let t := |l|
  have ht : 0<t := by dsimp [t]; linarith
  have hu : 0<u := by linarith
  have hut : 0<u*t := mul_pos hu ht
  have hreal := real_det V
  rw [hd,Int.cast_one] at hreal
  have htr := trace_of_eigen (castMat V) _ l hreal he
  rw [real_trace] at htr
  calc
    |(V.trace:ℝ)| = |l+l⁻¹| := by rw [htr]
    _ ≤ t+t⁻¹ := by simpa [t,abs_inv] using abs_add_le l l⁻¹
    _ ≤ u+u⁻¹ := by
      have H : 0 ≤ (u-t)*(u*t-1) := mul_nonneg (sub_nonneg.mpr h₁) (by nlinarith)
      field_simp
      nlinarith
    _ = 2*c := by
      have hin := eq_inv_of_mul_eq_one_right (pell_unit_inverse hp)
      change unit D c b + (unit D c b)⁻¹ = _
      rw [← hin]
      unfold unit conjUnit
      ring

/-- No proper positive power in PSL2(ℤ), expressed faithfully in SL2(ℤ)
by allowing either sign of the nominated representative. -/
def ProjectivelyPrimitive (A : IM) : Prop :=
  ∀ (V : IM) (k : ℕ), V.det=1 → 2≤k → V^k ≠ A ∧ V^k ≠ -A

theorem primitive_tMat {D c b a : ℕ} (hD : 1<D) (hs : Squarefree D)
    (hp : Pell D c b) (hc : 1<c) (hb : 0<b) (hg : content c a<c) :
    ProjectivelyPrimitive (tMat c a) := by
  intro V k hd hk
  have hpw : ¬ (V^k = tMat c a ∨ V^k = -tMat c a) := by
    intro hh
    have hc₀ : 0<c := by omega
    obtain ⟨l,hl,hlpow⟩ := power_root_eigen hp hc₀ V k hh
    obtain ⟨hl₀,hl₁⟩ := root_abs_bounds (unit_gt_one (by omega) hc₀ hb) hk hlpow
    exact root_trace_exclusion hD hs hp hc hb hg V hd l hl hl₀
      (trace_abs_bound_from_eigen hp V hd l hl hl₀ hl₁)
  exact ⟨fun h=>hpw (Or.inl h),fun h=>hpw (Or.inr h)⟩

#print axioms power_root_eigen
#print axioms primitive_tMat
end
end OSP.Chaos
