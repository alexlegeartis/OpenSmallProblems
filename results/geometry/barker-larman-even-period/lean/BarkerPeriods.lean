import BarkerFinite
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Group.Nat.Even

open Set Function
namespace OSP.Barker
namespace LiftPair
variable (P : LiftPair)

def Returns (a : ℝ) (n : ℕ) : Prop := ∃ k : ℤ, (P.F^[n]) a = a+k*P.T

theorem endpoint_return {a b : ℝ} (h : P.IsGap a b) {n : ℕ} {k : ℤ}
    (hr : (P.F^[n]) a = a+k*P.T) : (P.F^[n]) b = b+k*P.T := by
  have hn := P.gap_iter h n
  rw [hr] at hn
  exact P.gap_unique_right hn (P.gap_translate k h)

theorem iterate_bounds (x : ℝ) {n : ℕ} (hn : 0<n) :
    x < (P.F^[n]) x ∧ (P.F^[n]) x < x+n*(P.T/2) := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => simpa using P.F_disp x
    | succ n ih =>
      rw [iterate_succ_apply']
      have hn := P.F_disp ((P.F^[n+1]) x)
      refine ⟨ih.1.trans hn.1,?_⟩
      push_cast at *
      linarith [ih.2,hn.2]

theorem return_sign (a : ℝ) {n : ℕ} (hn : 0<n) {k : ℤ}
    (hk : (P.F^[n]) a = a+k*P.T) : 0<k := by
  have hh := (P.iterate_bounds a hn).1
  rw [hk] at hh
  exact_mod_cast pos_of_mul_pos_left (by linarith : 0<(k:ℝ)*P.T) P.T_pos.le

theorem gap_return_even {a b : ℝ} (h : P.IsGap a b) {n : ℕ} (hn : P.Returns a n) :
    Even n := by
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith [h.1],by dsimp [x]; linarith [h.1]⟩
  let S : ℕ → Prop := fun i => P.F ((P.F^[i]) x) < P.G ((P.F^[i]) x)
  have flip (i : ℕ) : S (i+1) ↔ ¬ S i := by
    have hm : StrictMono (P.F^[i] : ℝ → ℝ) := P.F.strictMono.iterate i
    have hi : (P.F^[i]) x ∈ Ioo ((P.F^[i]) a) ((P.F^[i]) b) := ⟨hm hx.1,hm hx.2⟩
    have hj : P.F ((P.F^[i]) x) ∈ Ioo (P.F ((P.F^[i]) a)) (P.F ((P.F^[i]) b)) :=
      ⟨P.F.strictMono hi.1,P.F.strictMono hi.2⟩
    have hgap := P.gap_iter h (i+1)
    have hmember : (P.F^[i+1]) x ∈ Ioo ((P.F^[i+1]) a) ((P.F^[i+1]) b) := by
      simpa only [iterate_succ_apply'] using hj
    have ne := hgap.2.2.2 _ hmember
    have hflip := P.gap_flip (P.gap_iter h i) hi hj
    simp only [S,iterate_succ_apply']
    constructor
    · intro hh hi'
      exact lt_asymm hh (hflip.mp hi')
    · intro hh
      rcases lt_trichotomy (P.F (P.F ((P.F^[i]) x))) (P.G (P.F ((P.F^[i]) x))) with hlt | he | hgt
      · exact hlt
      · exact (ne (by simpa only [iterate_succ_apply'] using he)).elim
      · exact (hh (hflip.mpr hgt)).elim
  have pattern (i : ℕ) : S i ↔ ((i%2=0 ∧ S 0) ∨ (i%2=1 ∧ ¬ S 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [flip,ih]
      have hA : (i+1)%2=0 ↔ i%2=1 := by omega
      have hB : (i+1)%2=1 ↔ i%2=0 := by omega
      have hh : i%2=0 ∨ i%2=1 := by omega
      rcases hh with h|h <;> simp [h,hA,hB]
  obtain ⟨k,hk⟩ := hn
  have hk' := P.endpoint_return h hk
  have hN : S n ↔ S 0 := by
    have hm : StrictMono (P.F^[n] : ℝ → ℝ) := P.F.strictMono.iterate n
    have hnx : (P.F^[n]) x ∈ Ioo (a+k*P.T) (b+k*P.T) := by
      rw [← hk,← hk']
      exact ⟨hm hx.1,hm hx.2⟩
    let z := (P.F^[n]) x-k*P.T
    have hz : z ∈ Ioo a b := ⟨by dsimp [z]; linarith [hnx.1],by dsimp [z]; linarith [hnx.2]⟩
    have hshift : ((P.F^[n]) x) = z+k*P.T := by dsimp [z]; ring
    have hsig : S n ↔ P.F z < P.G z := by
      dsimp [S]
      rw [hshift,P.translate_F,P.translate_G,add_lt_add_iff_right]
    have hc := P.coincidence_nonempty
    let y := (P.F a + P.F b)/2
    have hy : y ∈ Ioo (P.F a) (P.F b) := by
      have hlt := P.F.strictMono h.1
      exact ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
    exact hsig.trans ((P.gap_flip h hz hy).trans ((P.gap_flip h hx hy).symm))
  rw [Nat.even_iff]
  by_contra hn'
  have ho : n%2=1 := by omega
  have hOpp : S n ↔ ¬ S 0 := by simpa [ho] using pattern n
  tauto

theorem least_period_even {a b : ℝ} (h : P.IsGap a b) {q : ℕ}
    (hq : 0<q) (hret : P.Returns a q) : Even q ∧ 4≤q := by
  have he := P.gap_return_even h hret
  refine ⟨he,?_⟩
  obtain ⟨k,hk⟩ := hret
  have hkpos := P.return_sign a hq hk
  have hkone : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have hlt := (P.iterate_bounds a hq).2
  rw [hk] at hlt
  have hq2 : 2 < q := by
    by_contra! hq2
    have hh : (q:ℝ) ≤ 2 := by exact_mod_cast hq2
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) P.T_pos.le, mul_nonneg (sub_nonneg.mpr hkone) P.T_pos.le]
  rcases he with ⟨d,hd⟩
  omega

#print axioms least_period_even
end LiftPair
end OSP.Barker
