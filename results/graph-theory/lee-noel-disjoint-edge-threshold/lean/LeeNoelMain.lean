import Mathlib.Analysis.SpecificLimits.Basic
import LeeNoelGrid
import LeeNoelUpper
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

theorem normalized_power (k l : ℕ) (hk : 0 < k) (p a : ℝ) (hp : 0 ≤ p) :
    ((8*a)*(2*p)^((l:ℝ)/(k:ℝ)))^k = (2:ℝ)^(3*k+l) * (a^k * p^l) := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp2 : 0 ≤ 2*p := by positivity
  have hl : ((2*p)^((l:ℝ)/(k:ℝ)))^k = (2*p)^l := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hp2, div_mul_cancel₀ _ hk0, Real.rpow_natCast]
  rw [mul_pow,hl,mul_pow (8:ℝ),mul_pow (2:ℝ),pow_add,pow_mul]
  norm_num
  ring

def RawCommonnessInput (Uncommon : ℕ → ℕ → Prop) : Prop :=
  ∀ k l : ℕ, 0 < k → (Uncommon k l ↔ ∃ W : Graphon,
    tri W ^ k * e W ^ l + tri (complement W) ^ k * e (complement W) ^ l <
      2 / (2:ℝ)^(3*k+l))

theorem graphon_normalization (k l : ℕ) (hk : 0 < k) (W : Graphon) :
    witnesses k (profile W).x (A (profile W)) (B (profile W)) (l/(k:ℝ)) ↔
    tri W ^ k * e W ^ l + tri (complement W) ^ k * e (complement W) ^ l <
      2 / (2:ℝ)^(3*k+l) := by
  have hp : P (profile W).x = 2*e W := by unfold P profile; ring
  have hq : Q (profile W).x = 2*e (complement W) := by
    rw [e_complement]
    unfold Q profile
    ring
  unfold witnesses red blue
  rw [hp,hq]
  change ((8*tri W)*(2*e W)^((l:ℝ)/(k:ℝ)))^k +
    ((8*tri (complement W))*(2*e (complement W))^((l:ℝ)/(k:ℝ)))^k < 2 ↔ _
  rw [normalized_power k l hk _ _ (edge_density_bounds W).1,
    normalized_power k l hk _ _ (edge_density_bounds (complement W)).1, ← mul_add]
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<2^(3*k+l)),mul_comm]

theorem normalize_commonness {Uncommon : ℕ → ℕ → Prop}
    (h : RawCommonnessInput Uncommon) : CommonnessInput Uncommon := by
  intro k l hk
  exact (h k l hk).trans (exists_congr fun W => (graphon_normalization k l hk W).symm)

#print axioms normalize_commonness

def DE (Uncommon : ℕ → ℕ → Prop) (k : ℕ) : ℕ := sInf {l | Uncommon k l}

theorem lee_noel_disjoint_edge_threshold (Uncommon : ℕ → ℕ → Prop)
    (commonRaw : RawCommonnessInput Uncommon) (cpt : ProfileCompactInput) (raz : RazborovInput) :
    ∃ ρ : ℝ,
      1964/1000 < ρ ∧ ρ < upperRate ∧
      feasible ρ ∧ (∀ r, feasible r → ρ ≤ r) ∧
      (∀ W : Graphon, (profile W).x ∈ Icc (1/10:ℝ) (1/3) →
        weak (profile W).x (A (profile W)) (B (profile W)) ρ →
        red (profile W).x (A (profile W)) ρ = 1 ∧ blue (profile W).x (B (profile W)) ρ = 1) ∧
      (∃ C > 0, ∀ᶠ k : ℕ in atTop, Uncommon k (DE Uncommon k) ∧
        |(DE Uncommon k:ℝ)-ρ*(k:ℝ)| ≤ C) := by
  have common := normalize_commonness commonRaw
  have hu : upperRate ∈ Ioc 0 R := by norm_num [upperRate,R]
  obtain ⟨u,hu',huf⟩ := strict_rate_down stepGraphon upper_graphon.1 hu upper_graphon.2
  obtain ⟨ρ,hρ,hmin⟩ := feasible_min cpt ⟨u,huf⟩
  have hlow := feasible_bracket raz hρ
  have hupper := (hmin u huf).trans_lt hu'
  have hge : 1 < ρ := by linarith
  have hle : ρ < R := hupper.trans (by norm_num [upperRate,R])
  have hbalance := minimizers_tight raz hρ hmin
  obtain ⟨hr,W,hx,hw⟩ := hρ
  obtain ⟨hR,hB⟩ := hbalance W hx hw
  obtain ⟨C₁,hC₁,hgrid⟩ := upper_grid ⟨by linarith,hle⟩ W hx hR hB
  obtain ⟨C₂,hC₂,δ0,hδ0,hlower⟩ := approximated_corner ρ ⟨hge,hle⟩
  refine ⟨ρ,hlow,hupper,⟨hr,W,hx,hw⟩,hmin,hbalance,max C₁ C₂,lt_of_lt_of_le hC₁ (le_max_left _ _),?_⟩
  filter_upwards [hgrid,one_div_small hδ0,eventually_ge_atTop 200] with k hgrid' hk hk200
  obtain ⟨l,hl,hlR,W',hW'⟩ := hgrid'
  have hk0 : 0 < k := by omega
  have hlu : Uncommon k l := (common k l hk0).2 ⟨W',hW'⟩
  have hus : Uncommon k (DE Uncommon k) := by
    unfold DE
    exact Nat.sInf_mem (show ({l : ℕ | Uncommon k l}).Nonempty from ⟨l,hlu⟩)
  have hDEle : DE Uncommon k ≤ l := by unfold DE; exact Nat.sInf_le hlu
  let r := (DE Uncommon k:ℝ)/(k:ℝ)
  have hrl : r ≤ (l:ℝ)/(k:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hDEle) hk.1.le
  have hrRange : r ∈ Icc 0 R := ⟨by unfold r; positivity,hrl.trans hlR⟩
  have hupperBound : (DE Uncommon k:ℝ)-ρ*(k:ℝ) ≤ C₁ := by
    have he := (div_le_iff₀ hk.1).1 (hrl.trans hl)
    rw [add_mul,div_mul_cancel₀ _ hk.1.ne'] at he
    linarith
  refine ⟨hus,abs_le.mpr ⟨?_,hupperBound.trans (le_max_left _ _)⟩⟩
  suffices hlowBound : ρ ≤ r+C₂/(k:ℝ) by
    have hh := mul_le_mul_of_nonneg_right hlowBound hk.1.le
    have hmul : r*(k:ℝ) = (DE Uncommon k:ℝ) := div_mul_cancel₀ _ hk.1.ne'
    rw [add_mul,hmul,div_mul_cancel₀ C₂ hk.1.ne'] at hh
    linarith [le_max_right C₁ C₂]
  by_cases hrr : ρ ≤ r
  · exact hrr.trans (le_add_of_nonneg_right (div_nonneg hC₂.le hk.1.le))
  obtain ⟨V,hV⟩ := (common k (DE Uncommon k) hk0).1 hus
  obtain ⟨G,hGx,hGw⟩ := can_orient V hV
  have hGm := normalized_middle hk200 hrRange G hGx hGw
  have hr1 := soft_rate_gt_one hk200 hrRange.1 G hGm hGw
  have hGx' : (profile G).x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hGm.1],by linarith [hGm.2]⟩
  have ha : 0 ≤ red (profile G).x (A (profile G)) r :=
    mul_nonneg (mul_nonneg (by norm_num) (triangle_bounds G).1) (Real.rpow_nonneg (P_pos hGx').le _)
  have hb : 0 ≤ blue (profile G).x (B (profile G)) r :=
    mul_nonneg (mul_nonneg (by norm_num) (triangle_bounds _).1) (Real.rpow_nonneg (Q_pos hGx').le _)
  obtain ⟨hRa,hBa⟩ := soft_factor_upper hk0 ha hb hGw
  obtain ⟨q,hq,hqr⟩ := hlower (1/(k:ℝ)) ⟨by positivity,hk.2⟩ G r
    ⟨hr1.le,le_of_not_ge hrr⟩ ⟨hGm.1.le,hGm.2.le⟩ hRa hBa
  have hminq := hmin q hq
  linarith only [hminq,(abs_le.mp hqr).2,show C₂*(1/(k:ℝ))=C₂/(k:ℝ) by ring]

theorem tendsto_rate_of_uniform_additive_bound (f : ℕ → ℕ) (ρ C : ℝ)
  (h : ∀ᶠ k : ℕ in atTop, |(f k : ℝ) - ρ * (k : ℝ)| ≤ C) :
    Tendsto (fun k : ℕ => (f k : ℝ)/(k : ℝ)) atTop (𝓝 ρ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [h,eventually_ge_atTop 1] with k hk hpos
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hpos
  rw [Real.norm_eq_abs, ← mul_div_cancel_right₀ ρ hk0.ne', ← sub_div, abs_div,
    abs_of_pos hk0]
  exact div_le_div_of_nonneg_right hk hk0.le

theorem lee_noel_disjoint_edge_threshold_and_limit (Uncommon : ℕ → ℕ → Prop)
    (commonRaw : RawCommonnessInput Uncommon) (cpt : ProfileCompactInput) (raz : RazborovInput) :
    ∃ ρ : ℝ,
      1964/1000 < ρ ∧ ρ < upperRate ∧
      feasible ρ ∧ (∀ r, feasible r → ρ ≤ r) ∧
      (∀ W : Graphon, (profile W).x ∈ Icc (1/10:ℝ) (1/3) →
        weak (profile W).x (A (profile W)) (B (profile W)) ρ →
        red (profile W).x (A (profile W)) ρ = 1 ∧ blue (profile W).x (B (profile W)) ρ = 1) ∧
      (∃ C > 0, ∀ᶠ k : ℕ in atTop, Uncommon k (DE Uncommon k) ∧
        |(DE Uncommon k:ℝ)-ρ*(k:ℝ)| ≤ C) ∧
      Tendsto (fun k : ℕ => (DE Uncommon k:ℝ)/(k:ℝ)) atTop (𝓝 ρ) := by
  obtain ⟨ρ,hlo,hhi,hf,hm,ht,C,hC,he⟩ := lee_noel_disjoint_edge_threshold Uncommon commonRaw cpt raz
  exact ⟨ρ,hlo,hhi,hf,hm,ht,⟨C,hC,he⟩,
    tendsto_rate_of_uniform_additive_bound _ _ _ (he.mono fun _ hk => hk.2)⟩

#print axioms lee_noel_disjoint_edge_threshold_and_limit
#print axioms lee_noel_disjoint_edge_threshold
end
end OSP.LeeNoel
