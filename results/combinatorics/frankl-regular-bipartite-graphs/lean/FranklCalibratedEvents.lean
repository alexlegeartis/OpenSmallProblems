import FranklConcrete
import FranklEventBounds

open Finset
open scoped BigOperators
namespace OSP.Frankl

theorem eventMean_absent_eq {β : Type} [Fintype β] (q : β→ℚ) (test : β→Prop) :
    eventMean q (fun b => ¬test b) = ReadScheme.probAbsent q test := by
  unfold eventMean ReadScheme.probAbsent
  exact sum_congr (by ext b; simp) (fun _ _ => rfl)

namespace HelperCalibration
variable {α : Type} [Fintype α] [DecidableEq α]
variable {F : Finset (Finset α)} {τ : ℚ} {t : ℕ} (H : HelperCalibration F τ t)

theorem calibrated_event_orbit (hF : F.Nonempty) (p : Pool H.L) (i : Helper.Bit α H.j) :
    eventMean (H.q p) (fun b => ¬Helper.data b i) *
      (∏ r : {r // r∈H.S.mask p i}, eventMean (H.q r.val) (fun b => ¬Helper.mark b)) = H.θ := by
  simp_rw [eventMean_absent_eq]
  exact H.calibrated_orbit hF p i

#print axioms calibrated_event_orbit
end HelperCalibration
end OSP.Frankl
