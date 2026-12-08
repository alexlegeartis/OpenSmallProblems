import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OSP.Thrackle
open scoped BigOperators

def charge (d h o : ℚ) : ℚ := d - 10 - 2*h/3 - o/4

def faceSlack (u a Q : ℚ) : ℚ := 9*u + a/4 - Q

theorem close_charge (n m chi U S : ℚ)
    (he : S = 87*n - 70*m - 90*chi) (hU : U ≤ 6*S)
    (hb : S = 9*U - (3*n - 2*m)) :
    206*m + 265*chi ≤ 256*n := by linarith

theorem close_charge_from_euler (n m f chi U S : ℚ)
    (he : n - m + f = chi) (hf : U = 2*m - 10*f)
    (hU : U ≤ 6*S) (hb : S = 9*U - (3*n - 2*m)) :
    206*m + 265*chi ≤ 256*n := by
  exact close_charge n m chi U S (by linarith) hU hb

def twelveTransitions (o : ℕ) : ℚ :=
  match o with
  | 0 => 0
  | 1 | 2 => 2
  | 3 | 4 => 4
  | _ => 6

theorem nonregular_twelve (o : ℕ) (ho : o < 6) (a Q b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : Q ≤ 12 - twelveTransitions o - b/2) :
    charge 12 0 o + (3/2)*b ≤ 6 * faceSlack (charge 12 0 o) a Q := by
  interval_cases o <;> norm_num [charge,twelveTransitions,faceSlack] at hQ ⊢ <;> linarith

theorem nonregular_fourteen_exceptional (a Q b : ℚ)
    (ha : 0 ≤ a) (hb : b ≤ 4) (hQ : Q ≤ 12) :
    charge 14 2 4 + (3/2)*b ≤ 6 * faceSlack (charge 14 2 4) a Q := by
  norm_num [charge,faceSlack]
  linarith

theorem nonregular_fourteen_generic (u a Q b : ℚ)
    (hu : 23/12 ≤ u) (ha : 0 ≤ a) (hb : b ≤ 7) (hQ : Q ≤ 14) :
    u + (3/2)*b ≤ 6 * faceSlack u a Q := by unfold faceSlack; linarith

theorem fourteen_mixed_lower (h o : ℕ) (hh : h ≤ 2) (hho : h+o ≤ 6)
    (hex : (h,o) ≠ (2,4)) : 23/12 ≤ charge 14 h o := by
  have ho : o ≤ 6 := by omega
  interval_cases h <;> interval_cases o <;> first | contradiction | omega | norm_num [charge]

theorem nonregular_sixteen (u a Q b : ℚ)
    (hu : 2 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ : Q ≤ 16 - b/2) :
    u + (3/2)*b ≤ 6 * faceSlack u a Q := by unfold faceSlack; linarith

theorem nonregular_large (d u a Q b : ℚ)
    (hd : 18 ≤ d) (hu : d/3 - 3 ≤ u) (ha : 0 ≤ a) (hb : b ≤ d/2) (hQ : Q ≤ d) :
    u + (3/2)*b ≤ 6 * faceSlack u a Q := by unfold faceSlack; linarith

theorem patch_triangle_bound (t i b : ℕ) (c : ℤ)
    (hc : c ≤ 1) (hb : 3 ≤ b)
    (he : (t : ℤ) = 2*(i : ℤ) + (b : ℤ) - 2*c)
    (hl : 3*t ≤ 4*(i+b)) : t ≤ 3*b := by omega

theorem patch_triangle_combinatorial (t v e b : ℕ)
    (hb : 3 ≤ b) (hl : 3*t ≤ 4*v) (hs : 2*e = 3*t+b)
    (he : (v : ℤ) - (e : ℤ) + (t : ℤ) ≤ 1) : t ≤ 3*b := by omega

theorem closed_subdivided_cubic_ratio (m n v e : ℕ)
    (hv : n = v + e) (hm : m = 2*e) (he : 3*v = 2*e) :
    5*m = 6*n := by omega

theorem assemble_global {ι : Type*} (F : Finset ι)
    (U regular vertex : ℚ) (u b s : ι → ℚ)
    (hU : U ≤ 6*regular + 6*vertex + ∑ i ∈ F, (u i + (3/2)*b i))
    (h : ∀ i ∈ F, u i + (3/2)*b i ≤ 6*s i) :
    U ≤ 6*(regular + vertex + ∑ i ∈ F, s i) := by
  have hsum := Finset.sum_le_sum h
  rw [← Finset.mul_sum] at hsum
  linarith

theorem assemble_boundary (U T r₁ r₂ r₃ r₄ RS VS NS : ℚ)
    (hU : U ≤ T/2 + NS) (ht : T ≤ 3 * (r₁+r₂+r₃+r₄))
    (hR : (3/2)*(r₁+r₃) ≤ 6*RS) (hV : (3/2)*r₂ ≤ 6*VS) :
    U ≤ 6*RS + 6*VS + (NS + (3/2)*r₄) := by linarith

theorem leading_improvement (n k : ℚ) :
    (87*n-90*k)/70 - (256*n-265*k)/206 = (n+5*k)/7210 := by ring

theorem bound_restore_leaves (n m k l : ℚ) (hl : 0 ≤ l)
    (h : 5*m ≤ 6*n ∨ 206*m + 265*k ≤ 256*n) :
    5*(m+l) ≤ 6*(n+l) ∨ 206*(m+l) + 265*k ≤ 256*(n+l) := by
  rcases h with h | h
  · left; linarith
  · right; linarith

theorem bound_components {ι : Type*} (F : Finset ι) (n m : ι → ℚ) (k : ℚ)
    (hk : 0 ≤ k) (hn : ∀ i ∈ F, 0 ≤ n i)
    (h : ∀ i ∈ F, 5*m i ≤ 6*n i ∨ 206*m i + 265*k ≤ 256*n i) :
    5*(∑ i ∈ F, m i) ≤ 6*(∑ i ∈ F, n i) ∨
    206*(∑ i ∈ F, m i) + 265*k ≤ 256*(∑ i ∈ F, n i) := by
  classical
  by_cases hw : ∀ i ∈ F, 5*m i ≤ 6*n i
  · left
    have hs := Finset.sum_le_sum hw
    simpa only [Finset.mul_sum] using hs
  · right
    push Not at hw
    obtain ⟨j,hj,hjw⟩ := hw
    have hj' := (h j hj).resolve_left (not_le_of_gt hjw)
    have hother : ∀ i ∈ F.erase j, 206 * m i ≤ 256 * n i := by
      intro i hi
      have hiF := Finset.mem_of_mem_erase hi
      have hin := hn i hiF
      rcases h i hiF with h1 | h2 <;> linarith
    have hs := Finset.sum_le_sum hother
    simp only [← Finset.mul_sum] at hs
    rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
    linarith

theorem bound_max (n m k : ℚ)
    (h : 5*m ≤ 6*n ∨ 206*m + 265*k ≤ 256*n) :
    m ≤ max (6*n/5) ((256*n - 265*k)/206) := by
  rcases h with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem bound_floor (n m k : ℕ)
    (h : (5*m : ℚ) ≤ 6*n ∨ (206*m : ℚ) + 265*k ≤ 256*n) :
    (m : ℤ) ≤ ⌊max ((6*n : ℚ)/5) (((256*n : ℚ)-265*k)/206)⌋ := by
  exact Int.le_floor.mpr (by exact_mod_cast bound_max n m k h)

theorem crossover_exact (n k : ℚ) :
    6*n/5 ≤ (256*n-265*k)/206 ↔ 1325*k ≤ 44*n := by
  constructor <;> intro h <;> linarith

#print axioms OSP.Thrackle.close_charge_from_euler
#print axioms OSP.Thrackle.nonregular_twelve
#print axioms OSP.Thrackle.nonregular_large
#print axioms OSP.Thrackle.patch_triangle_bound
#print axioms OSP.Thrackle.assemble_global
end OSP.Thrackle
