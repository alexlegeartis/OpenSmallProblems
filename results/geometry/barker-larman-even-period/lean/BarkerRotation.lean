import BarkerPeriods
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Analysis.SpecificLimits.Basic

open Set Function Filter
open scoped Topology
namespace OSP.Barker

/-- Usual lifted rotation number, without choosing a representative mod 1. -/
def RotationIs (F : ℝ → ℝ) (T θ : ℝ) : Prop :=
  ∀ x, Tendsto (fun n : ℕ => ((F^[n]) x - x) / (n*T)) atTop (𝓝 θ)

theorem eq_of_strict_iterate_fixed (f : ℝ → ℝ) (hf : StrictMono f)
    (x : ℝ) {n : ℕ} (hn : 0<n) (he : (f^[n]) x = x) : f x=x := by
  rcases lt_trichotomy (f x) x with h|h|h
  · have hh (k : ℕ) : (f^[k]) (f x) ≤ f x := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => simpa only [iterate_succ_apply'] using (hf.monotone ih).trans (hf.monotone h.le)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply] at he
    have hh' := hh k
    rw [he] at hh'
    exact False.elim (h.not_ge hh')
  · exact h
  · have hh (k : ℕ) : f x ≤ (f^[k]) (f x) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => simpa only [iterate_succ_apply'] using (hf.monotone h.le).trans (hf.monotone ih)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply] at he
    have hh' := hh k
    rw [he] at hh'
    exact False.elim (h.not_ge hh')

namespace LiftPair
variable (P : LiftPair)

theorem coprime_of_least (a : ℝ) {p q : ℕ} (hq : 0<q)
    (hPer : (P.F^[q]) a = a+p*P.T)
    (hmin : ∀ n, 0<n → P.Returns a n → q≤n) : p.Coprime q := by
  let d := p.gcd q
  have hd : 0<d := Nat.gcd_pos_of_pos_right _ hq
  let Q := q/d
  let A := p/d
  have hQ : Q*d=q := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hA : A*d=p := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hQpos : 0<Q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at hQ
    exact hq.ne' hQ.symm
  let H : ℝ → ℝ := fun x => (P.F^[Q]) x + (- (A : ℤ))*P.T
  have hH : StrictMono H := fun _ _ hlt => add_lt_add_left ((P.F.strictMono.iterate Q) hlt) _
  have hI (i : ℕ) :
      (H^[i]) a = (P.F^[Q*i]) a + (- (A : ℤ)*(i:ℤ))*P.T := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply',ih]
      dsimp only [H]
      have hshift := P.iter_add Q ((P.F^[Q*i]) a) (-(A:ℤ)*(i:ℤ))
      push_cast at hshift
      simp only [Int.cast_natCast] at *
      rw [hshift,← iterate_add_apply,Nat.mul_succ,add_comm (Q*i)]
      push_cast
      ring
  have hfix : (H^[d]) a=a := by
    rw [hI,hQ,hPer,← hA]
    push_cast
    ring
  have hz := eq_of_strict_iterate_fixed H hH a hd hfix
  have hret : P.Returns a Q := by
    refine ⟨A,?_⟩
    dsimp [H] at hz
    push_cast at *
    linarith
  have hmq := hmin Q hQpos hret
  have hdone : d=1 := by
    by_contra hne
    have hl : Q * 1 < Q*d := Nat.mul_lt_mul_of_pos_left (by omega) hQpos
    omega
  exact hdone

theorem period_multiples (a : ℝ) {p q : ℕ} (h : (P.F^[q]) a = a+p*P.T)
    (j : ℕ) : (P.F^[q*j]) a = a+(p*j:ℕ)*P.T := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,add_comm (q*j),iterate_add_apply,ih]
    have hi : (P.F^[q]) (a + ((p*j:ℕ):ℝ)*P.T) =
        (P.F^[q]) a + ((p*j:ℕ):ℝ)*P.T := by
      simpa only [Int.cast_natCast] using P.iter_add q a (↑(p*j):ℤ)
    rw [hi,h,Nat.mul_succ]
    push_cast
    ring

theorem rotation_of_period (a : ℝ) {p q : ℕ} (hq : 0<q)
    (hPer : (P.F^[q]) a = a+p*P.T) :
    RotationIs P.F P.T ((p:ℝ)/q) := by
  intro x
  obtain ⟨k,hk⟩ := fundamental P.T P.T_pos (x-a)
  have hl : a+(k:ℝ)*P.T ≤ x := by linarith [hk.1]
  have hu : x ≤ a+(((k:ℤ)+1:ℤ):ℝ)*P.T := by push_cast; linarith [hk.2]
  have hi (n : ℕ) : |(P.F^[n]) x-x-(n:ℝ)*((p:ℝ)/q)*P.T| ≤ ((p:ℝ)+1)*P.T := by
    have hm := P.F.monotone.iterate n
    have hL := hm hl
    have hU := hm hu
    rw [P.iter_add] at hL hU
    have hSeq : Monotone (fun i : ℕ => (P.F^[i]) a) := monotone_nat_of_le_succ (fun i => by
      rw [iterate_succ_apply']
      exact (P.F_disp _).1.le)
    let j := n/q
    have hj1 : q*j ≤ n := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have hj2 : n ≤ q*(j+1) := by
      have ht := Nat.mod_lt n hq
      have hb := Nat.mod_add_div n q
      dsimp [j]
      rw [Nat.mul_succ]
      omega
    have hA := hSeq hj1
    have hB := hSeq hj2
    dsimp only at hA hB
    rw [P.period_multiples a hPer] at hA hB
    have hqp : 0<(q:ℝ) := by exact_mod_cast hq
    have hna : (j:ℝ) ≤ n/(q:ℝ) := (le_div_iff₀ hqp).mpr (by
      rw [mul_comm]
      exact_mod_cast hj1)
    have hnb : n/(q:ℝ) ≤ (j:ℝ)+1 := (div_le_iff₀ hqp).mpr (by
      have hZ : (n:ℝ) ≤ (q:ℝ)*((j:ℝ)+1) := by exact_mod_cast hj2
      linarith [show ((j:ℝ)+1)*(q:ℝ) = (q:ℝ)*((j:ℝ)+1) by ring])
    have hpT : 0≤(p:ℝ)*P.T := mul_nonneg (by positivity) P.T_pos.le
    have hna' := mul_le_mul_of_nonneg_right hna hpT
    have hnb' := mul_le_mul_of_nonneg_right hnb hpT
    push_cast at *
    rw [abs_le]
    have he : (n:ℝ)/(q:ℝ)*((p:ℝ)*P.T) = (n:ℝ)*((p:ℝ)/q)*P.T := by ring
    rw [he] at hna' hnb'
    constructor <;> linarith
  have hErr : Tendsto (fun n : ℕ => ((P.F^[n]) x-x)/(n*P.T)-(p:ℝ)/q) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => ((p:ℝ)+1) * (1/(n:ℝ))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      have hnt : 0<(n:ℝ)*P.T := mul_pos hn' P.T_pos
      have he : ((P.F^[n]) x-x)/(n*P.T)-(p:ℝ)/q =
          ((P.F^[n]) x-x-(n:ℝ)*((p:ℝ)/q)*P.T)/(n*P.T) := by
        field_simp [P.T_pos.ne']
      rw [Real.norm_eq_abs,he,abs_div,abs_of_pos hnt]
      calc
        _ ≤ (((p:ℝ)+1)*P.T)/((n:ℝ)*P.T) := div_le_div_of_nonneg_right (hi n) hnt.le
        _ = _ := by field_simp [P.T_pos.ne']
    · simpa using (tendsto_const_nhds (x:=((p:ℝ)+1))).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  convert hErr.add (tendsto_const_nhds (x:=((p:ℝ)/q))) using 1
  · ext n
    ring
  · simp

end LiftPair
end OSP.Barker
