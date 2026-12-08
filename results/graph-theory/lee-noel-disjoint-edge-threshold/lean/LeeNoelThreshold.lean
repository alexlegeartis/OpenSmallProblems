import LeeNoelGraphon
import LeeNoelBracketComplete
import LeeNoelCompact
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

def tripleProfile (W : Graphon) : ℝ × ℝ × ℝ :=
  ((profile W).x,(profile W).a,(profile W).b)

def ProfileCompactInput : Prop := IsCompact (Set.range tripleProfile)

/-- The specialization of the published graphon commonness criterion (disjoint-union multiplicativity). -/
def CommonnessInput (Uncommon : ℕ → ℕ → Prop) : Prop :=
  ∀ k l : ℕ, 0 < k → (Uncommon k l ↔
    ∃ W : Graphon, witnesses k (profile W).x (A (profile W)) (B (profile W)) (l/(k:ℝ)))

def RazborovInput : Prop :=
  ∀ W : Graphon, (profile W).x ∈ Icc (0:ℝ) (1/3) →
    triLower (rz (profile W).x) ≤ A (profile W)

def feasible (r : ℝ) : Prop :=
  r ∈ Icc 0 R ∧ ∃ W : Graphon, (profile W).x ∈ Icc (1/10:ℝ) (1/3) ∧
    weak (profile W).x (A (profile W)) (B (profile W)) r

theorem high_red_gt_one (W : Graphon) {r : ℝ} (hx : 1/3 ≤ (profile W).x) (hr : 0 ≤ r) :
    1 < red (profile W).x (A (profile W)) r := by
  have hp : (2:ℝ)/3 ≤ e W := by change 1/3 ≤ 2*e W-1 at hx; linarith
  have ha0 : (2:ℝ)/9 ≤ tri W := by
    nlinarith only [high_triangle W, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*e W+1/3 by linarith)]
  have hA : (16:ℝ)/9 ≤ A (profile W) := by unfold A profile; linarith
  have hP : 1 ≤ P (profile W).x := by unfold P; linarith
  unfold red
  apply (show (1:ℝ) < 16/9 by norm_num).trans_le
  exact le_trans hA (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hP hr))

theorem normalized_excludes_high (W : Graphon) {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hx : 1/3 ≤ (profile W).x) (hr : 0 ≤ r) :
    ¬ witnesses k (profile W).x (A (profile W)) (B (profile W)) r := by
  intro hw
  have hp : (2:ℝ)/3 ≤ e W := by change 1/3 ≤ 2*e W-1 at hx; linarith
  have ha0 : (2:ℝ)/9 ≤ tri W := by
    nlinarith only [high_triangle W, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*e W+1/3 by linarith)]
  have hA : (16:ℝ)/9 ≤ A (profile W) := by unfold A profile; linarith
  have hP : 1 ≤ P (profile W).x := by unfold P; linarith
  have hred : 16/9 ≤ red (profile W).x (A (profile W)) r :=
    hA.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hP hr))
  have hB : 0 ≤ blue (profile W).x (B (profile W)) r :=
    mul_nonneg (by unfold B profile; dsimp; exact mul_nonneg (by norm_num) (triangle_bounds _).1)
      (Real.rpow_nonneg (by unfold Q profile; dsimp; linarith [(edge_density_bounds W).2]) _)
  have hpow : (2:ℝ) < red (profile W).x (A (profile W)) r ^ k := by
    apply (show (2:ℝ) < (16/9:ℝ)^2 by norm_num).trans_le
    exact (pow_le_pow_right₀ (by norm_num) hk).trans (pow_le_pow_left₀ (by norm_num) hred _)
  unfold witnesses at hw
  linarith only [hpow,hw,pow_nonneg hB k]

theorem can_orient {k : ℕ} {r : ℝ} (W : Graphon)
    (hw : witnesses k (profile W).x (A (profile W)) (B (profile W)) r) :
    ∃ W' : Graphon, 0 ≤ (profile W').x ∧
       witnesses k (profile W').x (A (profile W')) (B (profile W')) r := by
  by_cases hx : 0 ≤ (profile W).x
  · exact ⟨W,hx,hw⟩
  · refine ⟨complement W, ?_, ?_⟩
    · rw [profile_complement]
      exact neg_nonneg.mpr (le_of_not_ge hx)
    · rw [profile_complement]
      unfold witnesses red blue A B P Q at hw ⊢
      dsimp only
      rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
      exact hw

theorem normalized_middle {k : ℕ} (hk : 200 ≤ k) {r : ℝ} (hr : r ∈ Icc 0 R) (W : Graphon)
    (hx : 0 ≤ (profile W).x)
    (hw : witnesses k (profile W).x (A (profile W)) (B (profile W)) r) :
    (profile W).x ∈ Ioo (1/10:ℝ) (1/3) := by
  constructor
  · by_contra! h
    have ha : 0 ≤ A (profile W) := mul_nonneg (by norm_num) (triangle_bounds W).1
    have hb : 0 ≤ B (profile W) := mul_nonneg (by norm_num) (triangle_bounds _).1
    exact small_witness_excluded hk ⟨hx,h⟩ hr ha hb (goodman W) hw
  · by_contra! h
    exact normalized_excludes_high W (by omega) h hr.1 hw

theorem feasible_middle {r : ℝ} (hr : r ∈ Icc 0 R) (W : Graphon)
    (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3))
    (hc : weak (profile W).x (A (profile W)) (B (profile W)) r) :
    (profile W).x ∈ Ioo (1/10:ℝ) (1/3) := by
  constructor
  · by_contra! hh
    exact small_weak_excluded ⟨by linarith [hx.1],hh⟩ hr (goodman W) hc
  · by_contra! hh
    exact (high_red_gt_one W hh hr.1).not_ge hc.1

theorem log_widths {x : ℝ} (hx : x ∈ Icc (1/10:ℝ) (1/3)) :
    S x ∈ Icc (1/20:ℝ) 1 ∧ U x ∈ Icc (1/20:ℝ) 1 := by
  have hP : 0 < P x := by unfold P; linarith [hx.1]
  have hQ : 0 < Q x := by unfold Q; linarith [hx.2]
  have hp := Real.log_le_sub_one_of_pos (inv_pos.mpr hP)
  have hq := Real.log_le_sub_one_of_pos (inv_pos.mpr hQ)
  rw [Real.log_inv] at hp hq
  have hPinv : (P x)⁻¹ ≤ 19/20 := by
    rw [inv_eq_one_div, div_le_iff₀ hP]
    unfold P
    linarith [hx.1]
  have hQinv : (Q x)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hQ]
    unfold Q
    linarith [hx.2]
  constructor
  · unfold S
    constructor
    · linarith
    · have h := Real.log_le_sub_one_of_pos hP
      rw [show P x-1 = x by unfold P; ring] at h
      linarith [hx.2]
  · unfold U
    constructor
    · have h := Real.log_le_sub_one_of_pos hQ
      rw [show Q x-1 = -x by unfold Q; ring] at h
      linarith [hx.1]
    · linarith

theorem red_shift {x A r d : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    red x A (r+d) = red x A r * Real.exp (d*S x) := by
  unfold red S
  rw [Real.rpow_add (P_pos hx), Real.rpow_def_of_pos (P_pos hx) d, mul_comm (Real.log (P x)) d, mul_assoc]

theorem blue_shift {x B r d : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    blue x B (r+d) = blue x B r * Real.exp (-d*U x) := by
  unfold blue U
  rw [Real.rpow_add (Q_pos hx), Real.rpow_def_of_pos (Q_pos hx) d, mul_comm (Real.log (Q x)) d, neg_mul_neg, mul_assoc]

theorem weak_from_redBlueLog {W : Graphon} {r : ℝ}
    (hx : (profile W).x ∈ Ioo (-1:ℝ) 1)
    (hr : redLog (profile W) r ≤ 0) (hb : blueLog (profile W) r ≤ 0) :
    weak (profile W).x (A (profile W)) (B (profile W)) r := by
  have hA : 0 ≤ A (profile W) := mul_nonneg (by norm_num) (triangle_bounds W).1
  have hB : 0 ≤ B (profile W) := mul_nonneg (by norm_num) (triangle_bounds _).1
  constructor
  · rcases eq_or_lt_of_le hA with h | h
    · unfold red; rw [← h,zero_mul]; norm_num
    · rw [red,Real.rpow_def_of_pos (P_pos hx),mul_comm (Real.log (P (profile W).x)), ← Real.exp_log h, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr hr
  · rcases eq_or_lt_of_le hB with h | h
    · unfold blue; rw [← h,zero_mul]; norm_num
    · rw [blue,Real.rpow_def_of_pos (Q_pos hx),mul_comm (Real.log (Q (profile W).x)), ← Real.exp_log h, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by simpa [blueLog,U,sub_eq_add_neg] using hb)

theorem soft_factor_upper {k : ℕ} (hk : 0 < k) {x A B r : ℝ}
    (ha : 0 ≤ red x A r) (hb : 0 ≤ blue x B r) (hw : witnesses k x A B r) :
    red x A r ≤ Real.exp (1/(k:ℝ)) ∧ blue x B r ≤ Real.exp (1/(k:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hpow : (Real.exp (1/(k:ℝ)))^k = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel hk'.ne']
  have h2 : 2 ≤ Real.exp 1 := by have h := Real.add_one_le_exp (1:ℝ); norm_num at h; exact h
  have hR := hw
  have hB := hw
  unfold witnesses at hR hB
  have hR' : red x A r ^ k ≤ (Real.exp (1/(k:ℝ)))^k := by rw [hpow]; linarith [pow_nonneg hb k]
  have hB' : blue x B r ^ k ≤ (Real.exp (1/(k:ℝ)))^k := by rw [hpow]; linarith [pow_nonneg ha k]
  exact ⟨(pow_le_pow_iff_left₀ ha (Real.exp_pos _).le hk.ne').1 hR',
    (pow_le_pow_iff_left₀ hb (Real.exp_pos _).le hk.ne').1 hB'⟩

theorem soft_rate_gt_one {k : ℕ} (hk : 200 ≤ k) {r : ℝ} (hr : 0 ≤ r) (W : Graphon)
    (hx : (profile W).x ∈ Ioo (1/10:ℝ) (1/3))
    (hw : witnesses k (profile W).x (A (profile W)) (B (profile W)) r) :
    1 < r := by
  by_contra! hr1
  let x := (profile W).x
  have hx0 : 0 < x := by linarith [hx.1]
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith [hx.2]⟩
  let τ := 1-1/(k:ℝ)
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hτ : (199:ℝ)/200 ≤ τ := by
    have hi : (1:ℝ)/(k:ℝ) ≤ 1/200 := by gcongr
    linarith
  have ht0 : 0 < τ := by linarith
  have ht1 : τ ≤ 1 := sub_le_self _ (by positivity)
  let γ := r/τ
  have hγ : 0 ≤ γ := div_nonneg hr ht0.le
  have hγ5 : γ ≤ 5/3 := by
    apply (div_le_iff₀ ht0).2
    linarith
  have hG := avg_sub_one_div_sq_mono (r := 5/3) (by norm_num) hx0 hx.2.le (by norm_num)
  have hmax : (avg (5/3) (1/3)-1)/(1/3:ℝ)^2 < 3 := by
    apply (div_lt_iff₀ (by norm_num)).2
    linarith only [good_13]
  have hh := (div_lt_iff₀ (sq_pos_of_pos hx0)).1 (hG.trans_lt hmax)
  have hN := avg_mono_exponent (show x ∈ Ico (0:ℝ) 1 from ⟨hx0.le,hx'.2⟩) hγ hγ5
  have h1 : 1 ≤ avg γ x := by
    rw [← avg_zero γ]
    exact avg_mono_x hγ (by simp) ⟨hx0.le,hx'.2⟩ hx0.le
  have hb := holder_normalized (show 1 < k by omega) hx'
    (show 0 ≤ A (profile W) from mul_nonneg (by norm_num) (triangle_bounds W).1)
    (show 0 ≤ B (profile W) from mul_nonneg (by norm_num) (triangle_bounds _).1) hw
  change A (profile W)+B (profile W) < 2*avg γ x^τ at hb
  have hh' : avg γ x^τ ≤ avg γ x := by simpa using Real.rpow_le_rpow_of_exponent_le h1 ht1
  have hgo := goodman W
  change 2+6*x^2 ≤ _ at hgo
  linarith only [hh,hb,hN,hh',hgo]

#print axioms soft_rate_gt_one
#print axioms soft_factor_upper
#print axioms normalized_middle
#print axioms feasible_middle
end
end OSP.LeeNoel
