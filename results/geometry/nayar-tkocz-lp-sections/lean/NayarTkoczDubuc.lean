import NayarTkoczTransfer
import NayarTkoczBasis
namespace OSP.NayarFull
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Dubuc (1977), Theorem 12, in nonnegative-integral notation. -/
def DubucInput : Prop :=
  ∀ {n : ℕ} (f g h : Coord n → ℝ≥0∞) (l : ℝ),
    0 < l → l < 1 → Measurable f → Measurable g → Measurable h →
    (∀ x, f x ≠ ∞) → (∀ x, g x ≠ ∞) → (∀ x, h x ≠ ∞) →
    0 < (∫⁻ x, f x) → (∫⁻ x, f x) ≠ ∞ →
    0 < (∫⁻ x, g x) → (∫⁻ x, g x) ≠ ∞ →
    (∀ x y, f x^(1-l) * g y^l ≤ h ((1-l) • x+l • y)) →
    (∫⁻ x, f x)^(1-l) * (∫⁻ x, g x)^l = (∫⁻ x, h x) →
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∃ w : Coord n, ∃ H : Coord n → ℝ≥0∞,
       (∀ᵐ z, h z = H z) ∧
       (∀ᵐ x, f x = c^(-l) * H (x-l • w)) ∧
       (∀ᵐ y, g y = c^(1-l) * H (y+(1-l) • w))

theorem density_strict {p : ℝ} (hp : 0 < p) {s t : ℝ} (hst : s ≠ t)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    rho p s^(1-l) * rho p t^l < rho p ((1-l)*s+l*t) := by
  have hst' : p*s ≠ p*t := fun hh => hst ((mul_left_cancel₀ hp.ne') hh)
  have hmix := strictConvexOn_exp.2 (mem_univ (p*s)) (mem_univ (p*t)) hst'
    (sub_pos.mpr hl') hl (show 1 - l + l = 1 by ring)
  simp only [smul_eq_mul] at hmix
  have he : (1-l)*(p*s-Real.exp (p*s))+l*(p*t-Real.exp (p*t)) <
      p*((1-l)*s+l*t)-Real.exp (p*((1-l)*s+l*t)) := by
    rw [show p*((1-l)*s+l*t) = (1-l)*(p*s)+l*(p*t) by ring]
    nlinarith only [hmix]
  unfold rho
  rw [Real.mul_rpow hp.le (Real.exp_pos _).le, Real.mul_rpow hp.le (Real.exp_pos _).le,
    mul_mul_mul_comm, ← Real.rpow_add hp, show 1-l+l = 1 by ring, Real.rpow_one]
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply mul_lt_mul_of_pos_left _ hp
  apply Real.exp_lt_exp.mpr
  simpa only [mul_comm (1-l), mul_comm l] using he

theorem weight_strict {p : ℝ} (hp : 0 < p) {s t : Coord n} (hst : s ≠ t)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    ENNReal.ofReal (weight p s)^(1-l) * ENNReal.ofReal (weight p t)^l <
      ENNReal.ofReal (weight p ((1-l) • s + l • t)) := by
  have nn (u : Coord n) : 0 < weight p u := Finset.prod_pos (fun i _ => rho_pos hp (u i))
  rw [ENNReal.ofReal_rpow_of_pos (nn s), ENNReal.ofReal_rpow_of_pos (nn t),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (nn s).le _)]
  apply (ENNReal.ofReal_lt_ofReal_iff (nn _)).2
  have pp (u : Coord n) (r : ℝ) :
      (weight p u)^r = ∏ i, (rho p (u i))^r := by
    unfold weight
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow (rho_pos hp _).le
        (Finset.prod_nonneg fun j _ => (rho_pos hp (u j)).le), ih]
  rw [pp, pp, ← Finset.prod_mul_distrib]
  apply Finset.prod_lt_prod
  · exact fun i _ => mul_pos (Real.rpow_pos_of_pos (rho_pos hp _) _) (Real.rpow_pos_of_pos (rho_pos hp _) _)
  · exact fun i _ => density_logconcave hp (s i) (t i) hl hl'
  · have : ∃ i, s i ≠ t i := by
      by_contra! h
      exact hst (funext h)
    obtain ⟨i,hi⟩ := this
    exact ⟨i,Finset.mem_univ i,density_strict hp hi hl hl'⟩

theorem dubuc_alignment (dubuc : DubucInput) {n : ℕ}
    (B W : Coord n → ℝ≥0∞) (hB : LogConcave B) (hW : LogConcave W)
    (hBpos : ∀ x, 0 < B x) (hBfin : ∀ x, B x ≠ ∞)
    (hWpos : ∀ x, 0 < W x) (hWfin : ∀ x, W x ≠ ∞)
    (hBM : Measurable B) (hWM : Measurable W)
    (hWstrict : ∀ {x y : Coord n}, x ≠ y → ∀ {l : ℝ}, 0 < l → l < 1 →
      W x^(1-l) * W y^l < W ((1-l) • x+l • y))
    (s t : Coord n) (l : ℝ) (hl : 0 < l) (hl' : l < 1) :
    let I (z : Coord n) := ∫⁻ x, W x * B (z+x)
    0 < I s → I s ≠ ∞ → 0 < I t → I t ≠ ∞ →
    I s^(1-l) * I t^l = I ((1-l) • s+l • t) →
    ∃ c : ℝ≥0∞, ∀ᵐ x, B (x+(t-s)) = c * B x := by
  dsimp only
  intro hIs hIsf hIt hItf hIeq
  let C (z x : Coord n) := W x * B (z+x)
  let m := (1-l) • s+l • t
  have hCmeas (z) : Measurable (C z) := hWM.mul (hBM.comp (measurable_const.add measurable_id))
  have hCfin (z x) : C z x ≠ ∞ := ENNReal.mul_ne_top (hWfin _) (hBfin _)
  have hCpos (z x) : 0 < C z x := by
    exact pos_iff_ne_zero.mpr (mul_ne_zero (hWpos _).ne' (hBpos _).ne')
  have hcoord (x y : Coord n) :
      (1-l) • (s+x) + l • (t+y) = m + ((1-l) • x + l • y) := by
    simp only [m, smul_add]
    abel
  have hPL (x y : Coord n) :
      C s x^(1-l) * C t y^l ≤ C m ((1-l) • x+l • y) := by
    unfold C
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hl'.le),
      ENNReal.mul_rpow_of_nonneg _ _ hl.le, mul_mul_mul_comm, ← hcoord]
    exact mul_le_mul' (hW x y l hl hl') (hB (s+x) (t+y) l hl hl')
  have hPLstrict (x y : Coord n) (hxy : x ≠ y) :
      C s x^(1-l) * C t y^l < C m ((1-l) • x+l • y) := by
    unfold C
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hl'.le),
      ENNReal.mul_rpow_of_nonneg _ _ hl.le, mul_mul_mul_comm, ← hcoord]
    apply lt_of_le_of_lt (mul_le_mul' le_rfl (hB (s+x) (t+y) l hl hl'))
    exact (ENNReal.mul_lt_mul_iff_left (hBpos _).ne' (hBfin _)).2 (hWstrict hxy hl hl')
  obtain ⟨c,hc,hcf,w,H,hH,hF,hG⟩ := dubuc (C s) (C t) (C m) l hl hl'
    (hCmeas _) (hCmeas _) (hCmeas _) (hCfin _) (hCfin _) (hCfin _)
    hIs hIsf hIt hItf hPL hIeq
  have hf' := (measurePreserving_add_right (volume : Measure (Coord n)) (l • w)).quasiMeasurePreserving.ae hF
  have hg' := (measurePreserving_add_right (volume : Measure (Coord n)) (-((1-l) • w))).quasiMeasurePreserving.ae hG
  have halign : ∀ᵐ z, C s (z + l • w) = c^(-l) * H z ∧
      C t (z - (1-l) • w) = c^(1-l) * H z ∧ C m z = H z := by
    filter_upwards [hf',hg',hH] with z fz gz hz
    exact ⟨by simpa using fz, by simpa [sub_eq_add_neg] using gz, hz⟩
  have hzero : w = 0 := by
    by_contra hw
    obtain ⟨z,hf,hg,hh⟩ := halign.exists
    let x := z+l • w
    let y := z-(1-l) • w
    have hz : (1-l) • x+l • y = z := by
      simp only [x,y,smul_add,smul_sub,smul_smul,mul_comm (1-l) l]
      calc
        _ = (1-l) • z + l • z := by abel
        _ = z := by rw [← add_smul, show 1-l+l = 1 by ring, one_smul]
    have hxy : x ≠ y := by
      intro hxy
      apply hw
      have he : l • w + (1-l) • w = 0 := by
        have eq : z + l • w = z + (-((1-l) • w)) := by simpa [x,y,sub_eq_add_neg] using hxy
        rw [add_left_cancel eq, neg_add_cancel]
      rw [← add_smul, show l+(1-l) = 1 by ring, one_smul] at he
      exact he
    have hstrict := hPLstrict x y hxy
    rw [hz, hf, hg, hh, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hl'.le),
      ENNReal.mul_rpow_of_nonneg _ _ hl.le, mul_mul_mul_comm, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hc.ne' hcf,
      show (-l)*(1-l)+(1-l)*l = 0 by ring, ENNReal.rpow_zero, one_mul,
      ← ENNReal.rpow_add _ _ (by rw [← hh]; exact (hCpos _ _).ne') (by rw [← hh]; exact hCfin _ _),
      show 1-l+l = 1 by ring, ENNReal.rpow_one] at hstrict
    exact (lt_irrefl _) hstrict
  subst w
  have hr : ∀ᵐ z, B (t+z) = c * B (s+z) := by
    filter_upwards [halign] with z hz
    simp only [smul_zero, add_zero, sub_zero] at hz
    have hC : C t z = c * C s z := by
      have he : c * c^(-l) = c^(1-l) := by
        calc
          c * c^(-l) = c^(1:ℝ) * c^(-l) := by rw [ENNReal.rpow_one]
          _ = c^(1-l) := by rw [← ENNReal.rpow_add _ _ hc.ne' hcf]; rfl
      rw [hz.1, hz.2.1, ← mul_assoc, he]
    unfold C at hC
    rw [mul_left_comm c] at hC
    exact (ENNReal.mul_left_inj (hWpos z).ne' (hWfin z)).1 (by simpa [mul_comm] using hC)
  have hlast := (measurePreserving_add_right (volume : Measure (Coord n)) (-s)).quasiMeasurePreserving.ae hr
  refine ⟨c, ?_⟩
  filter_upwards [hlast] with x hx
  convert hx using 2 <;> abel

#print axioms dubuc_alignment
#print axioms weight_strict
end
end OSP.NayarFull
