import BarkerGaps
import Mathlib.Algebra.Order.Floor.Ring

open Set Function
namespace OSP.Barker

theorem fundamental (T : ℝ) (hT : 0<T) (x : ℝ) :
    ∃ k : ℤ, x-k*T ∈ Ico 0 T := by
  refine ⟨⌊x/T⌋,?_⟩
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le _)),
    sub_lt_iff_lt_add.mpr (by simpa [add_mul,add_comm] using
      ((div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x/T))))⟩

namespace LiftPair
variable (P : LiftPair)

theorem gap_iter {a b : ℝ} (h : P.IsGap a b) (n : ℕ) :
    P.IsGap ((P.F^[n]) a) ((P.F^[n]) b) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [iterate_succ_apply'] using P.gap_transport ih

theorem iter_add (n : ℕ) (x : ℝ) (k : ℤ) :
    (P.F^[n]) (x+k*P.T) = (P.F^[n]) x+k*P.T := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply',ih,P.translate_F]

theorem iter_same {a : ℝ} (ha : P.F a = P.G a) (n : ℕ) :
    (P.F^[n]) a = (P.G^[n]) a ∧ P.F ((P.F^[n]) a) = P.G ((P.F^[n]) a) := by
  induction n with
  | zero => exact ⟨rfl,ha⟩
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact ⟨ih.2.trans (congrArg P.G ih.1),P.eq_at_F ih.2⟩

/-- Positive lower widths along one orbit force recurrence modulo the period. -/
theorem gap_recurrence_of_width {a b η : ℝ} (h : P.IsGap a b) (hη : 0<η)
    (hb : ∀ n : ℕ, η ≤ (P.F^[n]) b - (P.F^[n]) a) :
    ∃ n : ℕ, 0<n ∧ ∃ k : ℤ, (P.F^[n]) a = a+k*P.T := by
  let x : ℕ → ℝ := fun n => (P.F^[n]) a
  let y : ℕ → ℝ := fun n => (P.F^[n]) b
  choose k hk using fun n => fundamental P.T P.T_pos (x n)
  let z : ℕ → ℝ := fun n => x n - k n * P.T
  have hz (n : ℕ) : z n ∈ Ico 0 P.T := hk n
  have hg (n : ℕ) : P.IsGap (z n) (y n - k n * P.T) := by
    simpa [z,x,y,sub_eq_add_neg] using P.gap_translate (-k n) (P.gap_iter h n)
  have sep (i j : ℕ) (hij : z i < z j) : η ≤ z j-z i := by
    have h1 := P.gap_ordered (hg i) (hg j) hij
    have h2 := hb i
    change y i - k i * P.T ≤ z j at h1
    change η ≤ y i - x i at h2
    dsimp [z] at *
    linarith
  let f : ℕ → ℤ := fun n => ⌊z n / η⌋
  have st (n : ℕ) : f n ∈ Finset.Icc (0:ℤ) ⌊P.T/η⌋ :=
    Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (hz n).1 hη.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hz n).2.le hη.le)⟩
  let f' : ℕ → ↥(Finset.Icc (0:ℤ) ⌊P.T/η⌋) := fun n => ⟨f n,st n⟩
  have hni : ¬ Injective f' := fun hinj => (Finite.of_injective f' hinj).false
  change ¬ (∀ ⦃a b : ℕ⦄, f' a = f' b → a = b) at hni
  push Not at hni
  obtain ⟨i,j,hij,hd⟩ := hni
  have hf : f i = f j := congrArg Subtype.val hij
  have zeq : z i = z j := by
    have aux (u v : ℕ) (hfloor : f u = f v) (hlt : z u < z v) : False := by
      have h1 : (f u : ℝ) * η ≤ z u := (le_div_iff₀ hη).mp (Int.floor_le _)
      have h2 : z v < ((f v : ℝ)+1)*η := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one _)
      rw [← hfloor,add_mul,one_mul] at h2
      linarith [sep u v hlt]
    rcases lt_trichotomy (z i) (z j) with hh|hh|hh
    · exact (aux i j hf hh).elim
    · exact hh
    · exact (aux j i hf.symm hh).elim
  have finish (u v : ℕ) (huv : u < v) (he : z u = z v) :
      ∃ n : ℕ, 0<n ∧ ∃ k : ℤ, (P.F^[n]) a = a+k*P.T := by
    refine ⟨v-u,by omega,k v-k u,?_⟩
    have hshift : x v = x u + ((k v - k u : ℤ) : ℝ)*P.T := by
      push_cast
      dsimp [z] at he
      linarith
    have hh : (P.F^[u]) ((P.F^[v-u]) a) =
        (P.F^[u]) (a+((k v-k u : ℤ):ℝ)*P.T) := by
      rw [P.iter_add,← iterate_add_apply,Nat.add_sub_of_le huv.le]
      exact hshift
    exact (P.F.injective.iterate _) hh
  rcases lt_or_gt_of_ne hd with hh|hh
  · exact finish i j hh zeq
  · exact finish j i hh zeq.symm

#print axioms LiftPair.gap_recurrence_of_width
end LiftPair
end OSP.Barker
