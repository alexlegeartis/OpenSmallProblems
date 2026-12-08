import Mathlib.Analysis.MeanInequalities
import LeeNoelSmall
namespace OSP.LeeNoel
noncomputable section
open Set

def red (x A r : ℝ) := A * P x^r
def blue (x B r : ℝ) := B * Q x^r
def weak (x A B r : ℝ) : Prop := red x A r ≤ 1 ∧ blue x B r ≤ 1
def strict (x A B r : ℝ) : Prop := red x A r < 1 ∧ blue x B r < 1
def witnesses (k : ℕ) (x A B r : ℝ) : Prop := red x A r ^ k + blue x B r ^ k < 2

theorem twoHolder {a b c d p q : ℝ} (h : p.HolderConjugate q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*c+b*d ≤ (a^p+b^p)^(1/p) * (c^q+d^q)^(1/q) := by
  let f : Fin 2 → ℝ := ![a,b]
  let g : Fin 2 → ℝ := ![c,d]
  have hf : ∀ i ∈ Finset.univ, 0 ≤ f i := by intro i _; fin_cases i <;> assumption
  have hg : ∀ i ∈ Finset.univ, 0 ≤ g i := by intro i _; fin_cases i <;> assumption
  simpa [f,g,Fin.sum_univ_two] using Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ h hf hg

theorem holder_normalized {k : ℕ} (hk : 1 < k) {x A B r : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : witnesses k x A B r) :
    A+B < 2 * avg (r/(1-1/(k:ℝ))) x^(1-1/(k:ℝ)) := by
  let τ := 1-1/(k:ℝ)
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have ht : 0 < τ := sub_pos.mpr ((div_lt_iff₀ hk0).2 (by simpa using hk'))
  let q := τ⁻¹
  have hq : 1/q = τ := by simp [q]
  have hconj : (k:ℝ).HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    change 1 < (k:ℝ) ∧ (k:ℝ)⁻¹ + (τ⁻¹)⁻¹ = 1
    rw [inv_inv, ← one_div]
    exact ⟨hk', by dsimp [τ]; ring⟩
  have hP := P_pos hx
  have hQ := Q_pos hx
  have hR : 0 ≤ red x A r := mul_nonneg ha (Real.rpow_nonneg hP.le _)
  have hB : 0 ≤ blue x B r := mul_nonneg hb (Real.rpow_nonneg hQ.le _)
  have hF := twoHolder hconj hR hB (Real.rpow_nonneg hP.le (-r)) (Real.rpow_nonneg hQ.le (-r))
  have hRA : red x A r * P x^(-r) = A := by
    rw [red, mul_assoc, ← Real.rpow_add hP, add_neg_cancel, Real.rpow_zero, mul_one]
  have hBA : blue x B r * Q x^(-r) = B := by
    rw [blue, mul_assoc, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hRA, hBA, hq, ← Real.rpow_mul hP.le, ← Real.rpow_mul hQ.le,
    Real.rpow_natCast, Real.rpow_natCast, show -r*q = -(r/τ) by simp [q,div_eq_mul_inv,neg_mul]] at hF
  have hv : 0 < P x ^ (-(r/τ)) + Q x ^ (-(r/τ)) :=
    add_pos (Real.rpow_pos_of_pos hP _) (Real.rpow_pos_of_pos hQ _)
  have hl : (red x A r ^ k + blue x B r ^ k)^(1/(k:ℝ)) < (2:ℝ)^(1/(k:ℝ)) :=
    Real.rpow_lt_rpow (add_nonneg (pow_nonneg hR _) (pow_nonneg hB _)) h (by positivity)
  apply hF.trans_lt
  have ht2 : (P x ^ (-(r/τ)) + Q x ^ (-(r/τ))) = 2 * avg (r/τ) x := by unfold avg; ring
  rw [ht2] at hv ⊢
  have hAvg : 0 < avg (r/τ) x := by linarith
  rw [← show (2:ℝ)^(1/(k:ℝ)) * (2*avg (r/τ) x)^τ =
    2*avg (r/τ) x^τ by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hAvg.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), show 1/(k:ℝ)+τ = 1 by simp [τ],Real.rpow_one]]
  exact mul_lt_mul_of_pos_right hl (Real.rpow_pos_of_pos hv _)

def R : ℝ := 197/100

theorem small_witness_excluded {k : ℕ} (hk : 200 ≤ k) {x A B r : ℝ}
    (hx : x ∈ Icc (0:ℝ) (1/10)) (hr : r ∈ Icc 0 R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hAB : 2+6*x^2 ≤ A+B) :
    ¬ witnesses k x A B r := by
  intro hw
  let τ := 1-1/(k:ℝ)
  let γ := r/τ
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hτ : (199:ℝ)/200 ≤ τ := by
    have hi : (1:ℝ)/(k:ℝ) ≤ 1/200 := by gcongr
    linarith
  have ht0 : 0 < τ := by linarith
  have ht1 : τ ≤ 1 := sub_le_self _ (by positivity)
  have hg : 0 ≤ γ := div_nonneg hr.1 ht0.le
  have hgR : γ ≤ R/(199/200) := by
    exact div_le_div_of_nonneg_right hr.2 ht0.le |>.trans (by
      apply div_le_div_of_nonneg_left (by norm_num [R]) (by norm_num) hτ)
  have hg2 : γ ≤ 2 := hgR.trans (by norm_num [R])
  have hpow := avg_small hg hg2 hx
  let U := γ*(γ+1)/2*x^2+(25/4)*x^4
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hpow' : avg γ x ≤ 1+U := by dsimp [U]; linarith only [hpow]
  have h0 : avg γ x^τ ≤ 1+τ*U := by
    apply (Real.rpow_le_rpow _ hpow' ht0.le).trans
      (rpow_one_add_le_one_add_mul_self (s := U) (by linarith) ht0.le ht1)
    exact div_nonneg (add_nonneg (Real.rpow_nonneg (P_pos ⟨by linarith [hx.1],by linarith [hx.2]⟩).le _) (Real.rpow_nonneg (Q_pos ⟨by linarith [hx.1],by linarith [hx.2]⟩).le _)) (by norm_num)
  have hcoeff : r*(γ+1) + (25/2)*τ*x^2 < 6 := by
    calc
      _ ≤ R*(R/(199/200)+1)+(25/2)*1*((1/10)^2) := by
        gcongr <;> first | exact hr.2 | exact hr.1 | exact hg | exact hgR | exact ht1 | exact ht0.le | exact hx.2 | exact hx.1 | norm_num [R] | linarith
      _ < _ := by norm_num [R]
  have hident : 2*(1+τ*U) = 2 + (r*(γ+1)+(25/2)*τ*x^2)*x^2 := by
    have htg : τ*γ = r := by dsimp [γ]; field_simp
    dsimp [U]
    calc
      _ = 2 + ((τ*γ)*(γ+1)+(25/2)*τ*x^2)*x^2 := by ring
      _ = _ := by rw [htg]
  have hlast := holder_normalized (show 1 < k by omega)
    (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],by linarith [hx.2]⟩) ha hb hw
  change A+B < 2*avg γ x^τ at hlast
  have hle : 2*avg γ x^τ ≤ 2+6*x^2 := by
    calc
      _ ≤ 2*(1+τ*U) := by gcongr
      _ = _ := hident
      _ ≤ _ := by gcongr
  exact (not_lt_of_ge hAB) (hlast.trans_le hle)

theorem small_weak_excluded {x A B r : ℝ}
    (hx : x ∈ Ioc (0:ℝ) (1/10)) (hr : r ∈ Icc 0 R)
    (hAB : 2+6*x^2 ≤ A+B) : ¬ weak x A B r := by
  intro h
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hred := h.1
  have hblue := h.2
  unfold red at hred
  unfold blue at hblue
  have hP := P_pos hx'
  have hQ := Q_pos hx'
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hP _), one_div, ← Real.rpow_neg hP.le] at hred
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hQ _), one_div, ← Real.rpow_neg hQ.le] at hblue
  have hA : A+B ≤ 2*avg r x := by unfold avg; linarith
  have hpow := avg_small hr.1 (by linarith [hr.2, show R < 2 by norm_num [R]]) ⟨hx.1.le,hx.2⟩
  have hcoef : r*(r+1)+(25/2)*x^2 < 6 := by
    calc
      _ ≤ R*(R+1)+(25/2)*((1/10)^2) := by
        gcongr <;> first | exact hr.1 | exact hr.2 | exact hx.1.le | exact hx.2 | linarith [hr.1] | norm_num [R]
      _ < _ := by norm_num [R]
  have hp : (r*(r+1)+(25/2)*x^2)*x^2 < 6*x^2 := mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hx.1)
  nlinarith only [hAB,hA,hpow,hp]

#print axioms small_witness_excluded
#print axioms small_weak_excluded
#print axioms holder_normalized
end
end OSP.LeeNoel
