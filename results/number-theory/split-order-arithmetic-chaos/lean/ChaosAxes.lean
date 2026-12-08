import ChaosMatrix
namespace OSP.Chaos
noncomputable section

def conjugateRoot (D c b a : ℕ) : ℝ :=
  ((c:ℝ)-a-b*Real.sqrt D)/c

theorem rootVal_gt_one {D c b a : ℕ} (h : Pell D c b) (hc : 1<c) (ha : a<c) :
    1 < rootVal D c b a := by
  have hc₀ : 0<(c:ℝ) := by positivity
  have hc₁ : 1<(c:ℝ) := by exact_mod_cast hc
  have ha₁ : (a:ℝ) ≤ c-1 := by
    have h : (a:ℝ)+1≤c := by exact_mod_cast ha
    linarith
  have hb₁ : 0 ≤ (b:ℝ)*Real.sqrt D := by positivity
  have hd : (Real.sqrt (D:ℝ))^2=D := Real.sq_sqrt (by positivity)
  have hp : (c:ℝ)^2 - ((b:ℝ)*Real.sqrt D)^2=1 := by
    linear_combination realPell h - (b:ℝ)^2*hd
  have hh : (c:ℝ)-1 < (b:ℝ)*Real.sqrt D := by nlinarith
  unfold rootVal
  apply (lt_div_iff₀ hc₀).2
  linarith

theorem conjugate_eigen {D c b a : ℕ} (h : Pell D c b) (hc : 0<c) :
    eigenAt (castMat (tMat c a)) (conjugateRoot D c b a) (conjUnit D c b^2) := by
  let x := conjugateRoot D c b a
  have hc' : (c:ℝ) ≠ 0 := by positivity
  have hd : (Real.sqrt (D:ℝ))^2 = D := Real.sq_sqrt (by positivity)
  have hm : (c:ℝ)*x = (c:ℝ)-a-b*Real.sqrt D := by
    dsimp [x,conjugateRoot]
    field_simp
  have hx : (c:ℝ)^2*x^2-2*(c:ℝ)*((c:ℝ)-a)*x + ((a:ℝ)^2-2*(a:ℝ)*c+1) = 0 := by
    calc
      _ = ((c:ℝ)*x-((c:ℝ)-a))^2-((c:ℝ)^2-1) := by ring
      _ = 0 := by
        rw [hm]
        ring_nf
        linear_combination -(realPell h) + (b:ℝ)^2*hd
  have hl : 2*(c:ℝ)^2*x+(2*(a:ℝ)*c-1) = (conjUnit D c b)^2 := by
    unfold conjUnit
    linear_combination (2*(c:ℝ))*hm + realPell h - (b:ℝ)^2*hd
  apply (eigenAt_iff ..).2
  change ((4*(c:ℤ)^2-2*(a:ℤ)*c-1 : ℤ):ℝ)*x +
    ((4*(a:ℤ)*c-2*(a:ℤ)^2-2 : ℤ):ℝ) = _ ∧
    ((2*(c:ℤ)^2 : ℤ):ℝ)*x + ((2*(a:ℤ)*c-1 : ℤ):ℝ) = _
  push_cast
  refine ⟨?_,hl⟩
  linear_combination x*hl-2*hx

theorem pell_axes_exact {D c b : ℕ} (h : Pell D c b) (hc : 0<c) (n a : ℕ) :
    let cn' := cn D c b n
    let bn' := bn D c b n
    (tMat cn' a).det=1 ∧
      eigenAt (castMat (tMat cn' a)) (rootVal D cn' bn' a) (unit D c b^(2*n)) ∧
      eigenAt (castMat (tMat cn' a)) (conjugateRoot D cn' bn' a) ((unit D c b^(2*n))⁻¹) := by
  dsimp
  have hi := pell_pos_left D c b hc n
  have hn := pell_next h n
  refine ⟨tMat_det ..,?_,?_⟩
  · rw [Nat.mul_comm 2 n,pow_mul,← pell_power D c b n]
    exact tMat_eigen D _ _ a hn hi
  · rw [Nat.mul_comm 2 n,pow_mul,← inv_pow,← pell_conj_power h]
    exact conjugate_eigen hn hi

#print axioms pell_axes_exact
#print axioms rootVal_gt_one
end
end OSP.Chaos
