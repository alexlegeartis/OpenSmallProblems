import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace OSP.NayarFull
noncomputable section
abbrev Coord (n : ℕ) := Fin n → ℝ
def Box (a : Fin n → E → ℝ) (t : Coord n) : Set E :=
  {x | ∀ i, |a i x| ≤ Real.exp (t i)}
def mix (l : ℝ) (s t : Coord n) : Coord n := fun i => (1-l)*s i+l*t i
def SymSupport {E : Type*} (K : Set E) (f : E → ℝ) : ℝ :=
  sSup (f '' K)
def Wulff {E : Type*} [AddCommGroup E] [Module ℝ E] (l : ℝ) (K L : Set E) : Set E :=
  {x | ∀ f : E →ₗ[ℝ] ℝ,
    f x ≤ SymSupport K f ^ (1-l) * SymSupport L f ^ l}
theorem wulff_subset_box {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin n → E →ₗ[ℝ] ℝ) (s t : Coord n) {l : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    Wulff l (Box (fun i => a i) s) (Box (fun i => a i) t) ⊆
      Box (fun i => a i) (mix l s t) := by
  have support {u : Coord n} {i : Fin n} {f : E →ₗ[ℝ] ℝ}
      (h : ∀ x, |f x| = |a i x|) :
      0 ≤ SymSupport (Box (fun i => a i) u) f ∧
      SymSupport (Box (fun i => a i) u) f ≤ Real.exp (u i) := by
    let A := (fun x => f x) '' Box (fun j => a j) u
    have hm : (0:ℝ) ∈ A := ⟨0, by simp [Box, (Real.exp_pos _).le], by simp⟩
    have hu : ∀ y ∈ A, y ≤ Real.exp (u i) := by
      rintro _ ⟨x,hx,rfl⟩
      exact (le_abs_self _).trans ((h x).le.trans (hx i))
    exact ⟨le_csSup ⟨_, hu⟩ hm, csSup_le ⟨0,hm⟩ hu⟩
  intro x hx i
  have bound (f : E →ₗ[ℝ] ℝ) (hf : ∀ x, |f x| = |a i x|) :
      f x ≤ Real.exp (mix l s t i) := by
    obtain ⟨hs0,hs⟩ := support (u := s) hf
    obtain ⟨ht0,ht⟩ := support (u := t) hf
    calc
      f x ≤ _ := hx f
      _ ≤ Real.exp (s i) ^ (1-l) * Real.exp (t i) ^ l :=
        mul_le_mul (Real.rpow_le_rpow hs0 hs (sub_nonneg.mpr hl'))
          (Real.rpow_le_rpow ht0 ht hl) (Real.rpow_nonneg ht0 _)
          (Real.rpow_nonneg (Real.exp_pos _).le _)
      _ = _ := by rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; simp [mix, mul_comm]
  exact abs_le.mpr ⟨by have h := bound (-a i) (by simp); simpa [neg_le] using h,
    bound (a i) (by simp)⟩
def energy (a : Fin n → E → ℝ) (p : ℝ) (t : Coord n) (x : E) : ℝ :=
  ∑ i, (Real.exp (-t i) * |a i x|)^p

def Section (a : Fin n → E → ℝ) (p : ℝ) (t : Coord n) : Set E :=
  {x | energy a p t x ≤ 1}

theorem energy_nonneg (a : Fin n → E → ℝ) (p : ℝ) (t : Coord n) (x : E) :
    0 ≤ energy a p t x :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) _

theorem energy_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin n → E →ₗ[ℝ] ℝ) (p : ℝ) (t : Coord n) (x : E) (r : ℝ) :
    energy (fun i => a i) p t (r • x) = |r|^p * energy (fun i => a i) p t x := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, abs_mul]
  rw [show Real.exp (-t i) * (|r| * |(a i) x|) =
      |r| * (Real.exp (-t i) * |(a i) x|) by ring,
    Real.mul_rpow (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]

theorem energy_sublevel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin n → E →ₗ[ℝ] ℝ) {p : ℝ} (hp : 0 < p) (t : Coord n) {v : ℝ}
    (hv : 0 < v) :
    {x | energy (fun i => a i) p t x ≤ v} =
      (fun x => (v^(1/p) : ℝ) • x) '' Section (fun i => a i) p t := by
  have hr : 0 < v^(1/p) := Real.rpow_pos_of_pos hv _
  have hrp : (v^(1/p))^p = v := by
    rw [← Real.rpow_mul hv.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  ext x
  constructor
  · intro hx
    change energy (fun i => a i) p t x ≤ v at hx
    refine ⟨(v^(1/p) : ℝ)⁻¹ • x, ?_, ?_⟩
    · change energy (fun i => a i) p t ((v^(1/p) : ℝ)⁻¹ • x) ≤ 1
      rw [energy_smul, abs_of_pos (inv_pos.mpr hr), Real.inv_rpow hr.le, hrp]
      exact (inv_mul_le_iff₀ hv).2 (by simpa using hx)
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rintro ⟨y,hy,rfl⟩
    change energy (fun i => a i) p t ((v^(1/p) : ℝ) • y) ≤ v
    rw [energy_smul, abs_of_pos hr, hrp]
    simpa using mul_le_mul_of_nonneg_left hy hv.le

#print axioms energy_sublevel
#print axioms wulff_subset_box
end
end OSP.NayarFull
