import BrannenBalance
import BrannenCenter

namespace OSP.Brannen
open MeasureTheory
open scoped ENNReal

def widthChart {n : ℕ} (w : Fin (n+1) → ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, |z i| ≤ w i.castSucc) ∧ |∑ i, z i| ≤ w (Fin.last n)}

theorem widthChart_volume_eq {m : ℕ} (w : Fin (m+2) → ℝ) (i : Fin (m+1)) :
    volume (widthChart w) =
      volume (chartBoxSlice (fun j => w (i.succAbove j).castSucc)
        (w i.castSucc) (w (Fin.last (m+1)))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i
  let g : (Fin (m+1) → ℝ) → (Fin m → ℝ) × ℝ := Prod.swap ∘ e
  have hg : MeasurePreserving g volume volume :=
    (Measure.measurePreserving_swap).comp (volume_preserving_piFinSuccAbove _ i)
  let s := chartBoxSlice (fun j => w (i.succAbove j).castSucc) (w i.castSucc)
    (w (Fin.last (m+1)))
  have hs : MeasurableSet s := (chartBoxSlice_closed _ _ _).measurableSet
  have hpre : g ⁻¹' s = widthChart w := by
    ext z
    change ((∀ j, |z (i.succAbove j)| ≤ w (i.succAbove j).castSucc) ∧
      |z i| ≤ w i.castSucc ∧ |(-∑ j, z (i.succAbove j))-z i| ≤ w (Fin.last (m+1))) ↔
      ((∀ j, |z j| ≤ w j.castSucc) ∧ |∑ j,z j| ≤ w (Fin.last (m+1)))
    rw [Fin.sum_univ_succAbove z i, show (-∑ j, z (i.succAbove j))-z i =
      -(z i+∑ j, z (i.succAbove j)) by ring, abs_neg]
    constructor
    · rintro ⟨h,h',h''⟩
      exact ⟨i.forall_iff_succAbove.mpr ⟨h',h⟩,h''⟩
    · rintro ⟨h,h'⟩
      exact ⟨fun j => h _, h i,h'⟩
  rw [← hpre, ← Measure.map_apply hg.measurable hs, hg.map_eq]

noncomputable def balanceLast {m : ℕ} (w : Fin (m+2) → ℝ) (i : Fin (m+1)) : Fin (m+2) → ℝ :=
  let u := (w i.castSucc + w (Fin.last (m+1)))/2
  Function.update (Function.update w i.castSucc u) (Fin.last (m+1)) u

theorem widthChart_volume_lt_balanceLast {m : ℕ} (w : Fin (m+2) → ℝ)
    (hw : ∀ j, 0 < w j) (i : Fin (m+1))
    (hne : w i.castSucc ≠ w (Fin.last (m+1))) :
    volume (widthChart w) < volume (widthChart (balanceLast w i)) := by
  rw [widthChart_volume_eq w i,widthChart_volume_eq (balanceLast w i) i]
  have hneLast (j : Fin (m+1)) : j.castSucc ≠ Fin.last (m+1) := by
    exact Fin.ne_of_lt (Fin.castSucc_lt_last j)
  have hneI (j : Fin m) : (i.succAbove j).castSucc ≠ i.castSucc := by
    exact fun h => (Fin.succAbove_ne i j) (Fin.castSucc_injective _ h)
  simp only [balanceLast, Function.update_self, Function.update_of_ne (hneLast _),
    Function.update_of_ne (hneI _)]
  exact volume_chartBoxSlice_lt_balanced _ (fun _ => hw _) (hw _).le (hw _).le hne

lemma balanceLast_pos {m : ℕ} (w : Fin (m+2) → ℝ)
    (hw : ∀ j, 0 < w j) (i : Fin (m+1)) :
    ∀ j, 0 < balanceLast w i j := by
  intro j
  unfold balanceLast
  by_cases hL : j = Fin.last (m+1)
  · subst j
    rw [Function.update_self]
    linarith [hw i.castSucc,hw (Fin.last (m+1))]
  · rw [Function.update_of_ne hL]
    by_cases hI : j = i.castSucc
    · subst j
      rw [Function.update_self]
      linarith [hw i.castSucc,hw (Fin.last (m+1))]
    · rw [Function.update_of_ne hI]
      exact hw j

lemma sum_width_balanceLast {m : ℕ} (w : Fin (m+2) → ℝ) (i : Fin (m+1)) :
    ∑ j, balanceLast w i j = ∑ j, w j := by
  have hneLast (j : Fin (m+1)) : j.castSucc ≠ Fin.last (m+1) :=
    Fin.ne_of_lt (Fin.castSucc_lt_last j)
  have hneI (j : Fin m) : (i.succAbove j).castSucc ≠ i.castSucc :=
    fun h => (Fin.succAbove_ne i j) (Fin.castSucc_injective _ h)
  rw [Fin.sum_univ_castSucc (balanceLast w i),Fin.sum_univ_castSucc w,
    Fin.sum_univ_succAbove (fun j => balanceLast w i j.castSucc) i,
    Fin.sum_univ_succAbove (fun j => w j.castSucc) i]
  simp only [balanceLast, Function.update_self, Function.update_of_ne (hneLast _),
    Function.update_of_ne (hneI _)]
  ring

theorem positive_maximizing_widths_eq_one {m : ℕ}
    (w : Fin (m+2) → ℝ) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = (m:ℝ)+2)
    (hmax : ∀ v : Fin (m+2) → ℝ, (∀ j, 0<v j) → (∑ j, v j = (m:ℝ)+2) →
      volume (widthChart v) ≤ volume (widthChart w)) : w = 1 := by
  have he (i : Fin (m+1)) : w i.castSucc = w (Fin.last (m+1)) := by
    by_contra hn
    exact (not_lt_of_ge (hmax _ (balanceLast_pos w hw i)
      ((sum_width_balanceLast w i).trans hs))) (widthChart_volume_lt_balanceLast w hw i hn)
  have hen (j : Fin (m+2)) : w j = w (Fin.last (m+1)) :=
    Fin.lastCases rfl he j
  have hc : w (Fin.last (m+1)) = 1 := by
    simp_rw [hen] at hs
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_ofNat] at hs
    exact (mul_left_cancel₀ (show (m:ℝ)+2 ≠ 0 by positivity) (by simpa using hs))
  funext j
  exact (hen j).trans hc

#print axioms positive_maximizing_widths_eq_one
#print axioms widthChart_volume_eq
#print axioms widthChart_volume_lt_balanceLast
end OSP.Brannen
