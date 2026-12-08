import RectangleRatios
import RectanglePiercing
import RectConstants
namespace OSP.Rectangle
open OSP.RectRamsey Finset

def RamseyAt (c : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F →
    c * Real.sqrt (Fintype.card ι:ℝ) ≤ max (alpha F:ℝ) (omega F:ℝ)

def PiercingBound (B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F →
    (tau F:ℝ) ≤ B * (alpha F:ℝ)

def REKRounding : Prop :=
  ∀ (g : ℝ), 1 ≤ g → ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Rect), Function.Injective F →
    (∀ (S : Finset ι), S.Nonempty →
      fractional (fun i : S => F i) ≤ g * (alpha (fun i : S => F i):ℝ)) →
    (tau F:ℝ) ≤ roundFactor g * fractional F

def REKFractionalEstimate : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Rect), Function.Injective F →
    fractional F ≤ A * (alpha F:ℝ) * loglogShift (alpha F)

theorem alpha_card_bound {ι : Type*} [Fintype ι] (F : ι → Rect) :
    alpha F ≤ Fintype.card ι := familyMax_le _ _ (fun s _ => card_le_univ s)

theorem omega_card_bound {ι : Type*} [Fintype ι] (F : ι → Rect) :
    omega F ≤ Fintype.card ι := familyMax_le _ _ (fun s _ => card_le_univ s)

private def singletonRect : Unit → Rect := fun _ => ⟨0,1,0,1,by norm_num,by norm_num⟩

theorem ramsey_at_le_one {c : ℝ} (hc : RamseyAt c) : c ≤ 1 := by
  have h := hc singletonRect (fun _ _ _ => Subsingleton.elim ..)
  have hA : (alpha singletonRect : ℝ) ≤ 1 := by exact_mod_cast alpha_card_bound singletonRect
  have hW : (omega singletonRect : ℝ) ≤ 1 := by exact_mod_cast omega_card_bound singletonRect
  exact (by simpa using h : c ≤ max (alpha singletonRect:ℝ) (omega singletonRect:ℝ)).trans
    (max_le hA hW)

theorem ramsey_to_diagonal {c : ℝ} (hc : 0 < c) (H : RamseyAt c) :
    DiagonalBound (c^2)⁻¹ := by
  intro ι _ _ F hF
  have h := H F hF
  have h₀ : (0:ℝ) ≤ c * Real.sqrt (Fintype.card ι:ℝ) := by positivity
  have h₂ := pow_le_pow_left₀ h₀ h 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h₂
  rw [← one_div,div_mul_eq_mul_div,one_mul,le_div_iff₀ (sq_pos_of_pos hc)]
  simpa [mul_comm] using h₂

theorem rounding_from_fractional (hR : REKRounding) {g : ℝ} (hg : 1 ≤ g)
    (hF : FractionalBound g) : PiercingBound (g * roundFactor g) := by
  intro ι _ _ F hI
  apply round_scale hg (hF F hI)
  apply hR g hg F hI
  intro S hS
  haveI : Nonempty S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  exact hF _ (hI.comp Subtype.val_injective)

theorem ramsey_to_piercing (hR : REKRounding) {c : ℝ} (hc : 0 < c) (H : RamseyAt c) :
    PiercingBound ((c^2)⁻¹ * roundFactor (c^2)⁻¹) := by
  have hg : 1 ≤ (c^2)⁻¹ := inverse_square_ge_one hc (ramsey_at_le_one H)
  have hg0 := zero_le_one.trans hg
  have h : FractionalBound (c^2)⁻¹ := product_to_fractional hg0
    (diagonal_to_product hg0 (ramsey_to_diagonal hc H))
  intro ι f n F hF
  exact @rounding_from_fractional hR _ hg h ι f n F hF

theorem piercing_to_ramsey {B : ℝ} (hB : 0 < B) (H : PiercingBound B) :
    RamseyAt (Real.sqrt B)⁻¹ := by
  intro ι _ _ F hI
  have h := ((uniform_fractional F).trans (fractional_le_tau F)).trans (H F hI)
  have hω : (0:ℝ) < omega F := by exact_mod_cast omega_pos F
  exact inverse_sqrt_from_product (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
    ((div_le_iff₀ hω).1 h)

theorem gyarfas_lehel_iff_rectangle_ramsey (hR : REKRounding) :
    (∃ B > 0, PiercingBound B) ↔ ∃ c > 0, RamseyAt c := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact ⟨_,by positivity,piercing_to_ramsey hB h⟩
  · rintro ⟨c,hc,h⟩
    have hg := inverse_square_ge_one hc (ramsey_at_le_one h)
    have hr : 0 < roundFactor (c^2)⁻¹ := by
      have h₀ := roundFactor_nonneg hg
      have he : 1 ≤ Real.exp (1 : ℝ) := by
        simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
      have hp : (1 : ℝ) ≤ (24 : ℝ) ^ (1/4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have harg : 1 ≤ 12 * Real.exp 1 * (24 : ℝ) ^ (1/4 : ℝ) * (c^2)⁻¹ :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hp) hg
      have hlog := Real.log_nonneg harg
      unfold roundFactor
      linarith
    exact ⟨_,mul_pos (lt_of_lt_of_le zero_lt_one hg) hr,ramsey_to_piercing hR hc h⟩

theorem quantitative_rectangle_ramsey (hR : REKFractionalEstimate) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ι → Rect), Function.Injective F →
      Real.sqrt ((Fintype.card ι:ℝ)/(A * loglogShift (Fintype.card ι))) ≤
        max (alpha F:ℝ) (omega F:ℝ) := by
  obtain ⟨A,hA,h⟩ := hR
  refine ⟨A,hA,fun {ι} _ _ F hI => ?_⟩
  have hb := (uniform_fractional F).trans (h F hI)
  have hω : (0:ℝ) < omega F := by exact_mod_cast omega_pos F
  have hs := (div_le_iff₀ hω).mp hb
  apply logarithmic_ramsey (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact_mod_cast alpha_card_bound F
  · exact hA
  · calc
      (Fintype.card ι:ℝ) ≤ A * (alpha F:ℝ) * loglogShift (alpha F) * (omega F:ℝ) := hs
      _ = _ := by ring

#print axioms gyarfas_lehel_iff_rectangle_ramsey
#print axioms ramsey_to_piercing
#print axioms piercing_to_ramsey
#print axioms quantitative_rectangle_ramsey
end OSP.Rectangle
