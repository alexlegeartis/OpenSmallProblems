import LeeNoelEffectiveBase
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

def closeBy (ε : ℝ) (W V : Graphon) : Prop :=
  |(profile W).x-(profile V).x| ≤ ε ∧
    |A (profile W)-A (profile V)| ≤ ε ∧ |B (profile W)-B (profile V)| ≤ ε

def rejected (ε u v : ℝ) (V : Graphon) : Prop :=
  1 < red ((profile V).x-ε) (max 0 (A (profile V)-ε)) u ∨
  1 < blue ((profile V).x+ε) (max 0 (B (profile V)-ε)) v

theorem reject_sound {ε u v r : ℝ}
    (hε : ε ∈ Icc (0:ℝ) (1/20)) (hu : 0 ≤ u) (hr : r ∈ Icc u v)
    (W V : Graphon) (hx : (profile W).x ∈ Icc (1/10:ℝ) (1/3))
    (hc : closeBy ε W V) (h : rejected ε u v V) :
    ¬ weak (profile W).x (A (profile W)) (B (profile W)) r := by
  obtain ⟨hX,hA,hB⟩ := hc
  have hX := abs_le.mp hX
  have hA := abs_le.mp hA
  have hB := abs_le.mp hB
  have hxl : (profile V).x - ε ≤ (profile W).x := by linarith [hX.1]
  have hxr : (profile W).x ≤ (profile V).x + ε := by linarith [hX.2]
  have hp : 1 ≤ P ((profile V).x-ε) := by unfold P; linarith [hX.2,hx.1,hε.2]
  have hq0 : 0 < Q ((profile V).x+ε) := by unfold Q; linarith [hX.1,hx.2,hε.2]
  have hq1 : Q ((profile V).x+ε) ≤ 1 := by unfold Q; linarith [hxr,hx.1]
  have hPN : P ((profile V).x-ε) ≤ P (profile W).x := by unfold P; linarith
  have hQN : Q ((profile V).x+ε) ≤ Q (profile W).x := by unfold Q; linarith
  have ha0 : 0 ≤ A (profile W) := mul_nonneg (by norm_num) (triangle_bounds W).1
  have hb0 : 0 ≤ B (profile W) := mul_nonneg (by norm_num) (triangle_bounds _).1
  have ha : max 0 (A (profile V)-ε) ≤ A (profile W) := max_le ha0 (by linarith [hA.1])
  have hb : max 0 (B (profile V)-ε) ≤ B (profile W) := max_le hb0 (by linarith [hB.1])
  have hR : red ((profile V).x-ε) (max 0 (A (profile V)-ε)) u ≤
      red (profile W).x (A (profile W)) r :=
    mul_le_mul ha ((Real.rpow_le_rpow_of_exponent_le hp hr.1).trans
      (Real.rpow_le_rpow (zero_le_one.trans hp) hPN (hu.trans hr.1)))
      (Real.rpow_nonneg (zero_le_one.trans hp) _) ha0
  have hS : blue ((profile V).x+ε) (max 0 (B (profile V)-ε)) v ≤
      blue (profile W).x (B (profile W)) r :=
    mul_le_mul hb ((Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hr.2).trans
      (Real.rpow_le_rpow hq0.le hQN (hu.trans hr.1)))
      (Real.rpow_nonneg hq0.le _) hb0
  intro hw
  exact h.elim (fun h => (not_lt_of_ge (hR.trans hw.1)) h) (fun h => (not_lt_of_ge (hS.trans hw.2)) h)

def ratePoint (L : ℝ) (s j : ℕ) : ℝ := L * (j:ℝ)/(s+1:ℕ)

def lowerCertificate (L ε : ℝ) (m s : ℕ) : Prop :=
  ∀ G : FiniteProfileGraph (m+1), ∀ j : Fin (s+1),
    (profile (ofFinite m G)).x ∈ Icc (1/10-ε) (1/3+ε) →
    rejected ε (ratePoint L s j) (ratePoint L s (j+1:ℕ)) (ofFinite m G)

theorem exists_rate_cell (L r : ℝ) (s : ℕ) (hL : 0 ≤ L) (hr : r ∈ Icc 0 L) :
    ∃ j : Fin (s+1), r ∈ Icc (ratePoint L s j) (ratePoint L s (j+1:ℕ)) := by
  rcases eq_or_lt_of_le hL with rfl|hL
  · have hr0 : r=0 := le_antisymm hr.2 hr.1
    subst r
    exact ⟨0,by simp [ratePoint]⟩
  by_cases hEnd : r=L
  · subst r
    refine ⟨⟨s,Nat.lt_succ_self _⟩, ?_, ?_⟩
    · unfold ratePoint
      apply (div_le_iff₀ (by positivity)).2
      push_cast
      nlinarith only [hL]
    · unfold ratePoint
      apply (le_div_iff₀ (by positivity)).2
      rfl
  have hS : (0:ℝ) < (s+1:ℕ) := by positivity
  let t := r*(s+1:ℕ)/L
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hr.1 hS.le) hL.le
  have htt : t < (s+1:ℕ) := (div_lt_iff₀ hL).2 (by
    simpa [mul_comm] using mul_lt_mul_of_pos_right (lt_of_le_of_ne hr.2 hEnd) hS)
  let j : Fin (s+1) := ⟨⌊t⌋₊,(Nat.floor_lt ht).2 htt⟩
  have hl := Nat.floor_le ht
  have hh := Nat.lt_floor_add_one t
  refine ⟨j,?_,?_⟩
  · apply (div_le_iff₀ hS).2
    have hl' := (le_div_iff₀ hL).1 hl
    simpa [ratePoint,j,mul_comm] using hl'
  · apply (le_div_iff₀ hS).2
    have hh' := (div_lt_iff₀ hL).1 hh
    simpa [ratePoint,j,mul_comm,Nat.cast_add] using hh'.le

theorem lowerCertificate_sound {L ε : ℝ} {m s : ℕ}
    (hε : ε ∈ Icc (0:ℝ) (1/20)) (hL : 0 ≤ L)
    (net : ∀ W : Graphon, ∃ G : FiniteProfileGraph (m+1), closeBy ε W (ofFinite m G))
    (h : lowerCertificate L ε m s) :
    ∀ r ∈ Icc 0 L, ¬ feasible r := by
  intro r hr hf
  obtain ⟨_,W,hx,hw⟩ := hf
  obtain ⟨G,hG⟩ := net W
  obtain ⟨j,hj⟩ := exists_rate_cell L r s hL hr
  have hd := abs_le.mp hG.1
  have hxG : (profile (ofFinite m G)).x ∈ Icc (1/10-ε) (1/3+ε) := ⟨by linarith [hx.1,hd.2],by linarith [hx.2,hd.1]⟩
  exact reject_sound hε (div_nonneg (mul_nonneg hL (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hj W _ hx hG (h G j hxG) hw

#print axioms lowerCertificate_sound
end
end OSP.LeeNoel
