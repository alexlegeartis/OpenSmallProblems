
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

open scoped BigOperators
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000
set_option maxHeartbeats 5000000
namespace OSP.OrdowskiPomerance

def T (q k : ℕ) : ℕ := Nat.sqrt (q^k)
def cutoff (q k : ℕ) : Prop := q^(k^2) ≤ 2^(T q k-1)

theorem cutoff_anchor_large (q : ℕ) (hq : 19 ≤ q) : cutoff q 2 := by
  have h (q : ℕ) (hq : 19 ≤ q) : q^4 ≤ 2^(q-1) := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      have hstep : (q+1)^4 ≤ 2*q^4 := by
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq
        rw [hu]
        nlinarith [Nat.zero_le u,Nat.zero_le (u^2),Nat.zero_le (u^3),Nat.zero_le (u^4)]
      calc
        _ ≤ 2*q^4 := hstep
        _ ≤ 2*2^(q-1) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [← Nat.pow_succ']; congr 1; omega
  unfold cutoff T
  rw [Nat.sqrt_eq']
  exact h q hq

theorem cutoff_anchor_small_step {q : ℕ} (hq : 5 ≤ q) (h : cutoff q 9) :
    cutoff (q+1) 9 := by
  let t := T q 9
  have ht2 : t^2 ≤ q^9 := Nat.sqrt_le' _
  have ht1 : t ≤ q^5 := by
    have hh : q^9 ≤ (q^5)^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have := Nat.sqrt_le_sqrt hh
    rw [Nat.sqrt_eq'] at this
    exact this
  have ht0 : 0 < t := by
    apply Nat.lt_of_lt_of_le (by decide : 0 < 1)
    exact Nat.le_sqrt'.mpr (Nat.one_le_pow _ _ (by omega))
  have hjump : t+q^3 ≤ T (q+1) 9 := by
    apply Nat.le_sqrt'.mpr
    have h1 : t*q^3 ≤ q^8 := by
      rw [show q^8=q^5*q^3 by rw [← pow_add]]
      exact Nat.mul_le_mul_right _ ht1
    have h2 : q^6 ≤ q^8 := Nat.pow_le_pow_right (by omega) (by decide)
    have h3 : q^9+3*q^8 ≤ (q+1)^9 := by
      nlinarith [Nat.zero_le q,Nat.zero_le (q^2),Nat.zero_le (q^3),Nat.zero_le (q^4),
        Nat.zero_le (q^5),Nat.zero_le (q^6),Nat.zero_le (q^7),Nat.zero_le (q^8)]
    nlinarith only [ht2,h1,h2,h3]
  have hc : 81 ≤ q^3 := (by decide : 81 ≤ 5^3).trans (Nat.pow_le_pow_left hq 3)
  have hp : (q+1)^81 ≤ 2^81*q^81 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  change q^81 ≤ 2^(t-1) at h
  change (q+1)^81 ≤ 2^(T (q+1) 9-1)
  calc
    _ ≤ 2^81*q^81 := hp
    _ ≤ 2^81*2^(t-1) := Nat.mul_le_mul_left _ h
    _ = 2^(81+(t-1)) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_anchor_small (q : ℕ) (hq : 3 ≤ q) : cutoff q 9 := by
  by_cases h : 5 ≤ q
  · clear hq
    induction q, h using Nat.le_induction with
    | base =>
      have ht : 1000 ≤ T 5 9 := Nat.le_sqrt'.mpr (by decide)
      exact (by norm_num1 : 5^(9^2) ≤ 2^999).trans (Nat.pow_le_pow_right (by decide) (by omega))
    | succ _ hq ih => exact cutoff_anchor_small_step hq ih
  · interval_cases q
    · have ht : 140 ≤ T 3 9 := Nat.le_sqrt'.mpr (by decide)
      exact (by norm_num1 : 3^(9^2) ≤ 2^139).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have ht : 512 ≤ T 4 9 := Nat.le_sqrt'.mpr (by decide)
      exact (by norm_num1 : 4^(9^2) ≤ 2^511).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem T_pos {q k : ℕ} (hq : 1 ≤ q) : 0 < T q k :=
  Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_sqrt'.mpr (Nat.one_le_pow _ _ (by omega)))

theorem cutoff_large_step {q k : ℕ} (hq : 19 ≤ q) (hk : 2 ≤ k) (h : cutoff q k) :
    cutoff q (k+1) := by
  have hT : 4*T q k ≤ T q (k+1) := by
    apply Nat.le_sqrt'.mpr
    rw [show q^(k+1)=q^k*q from pow_succ _ _, mul_pow]
    change 16*(T q k)^2 ≤ q^k*q
    have hh : (T q k)^2 ≤ q^k := Nat.sqrt_le' _
    calc
      _ ≤ 16*q^k := Nat.mul_le_mul_left _ hh
      _ ≤ _ := by rw [Nat.mul_comm 16]; exact Nat.mul_le_mul_left _ (by omega)
  have hpos := T_pos (q := q) (k := k) (by omega)
  have hk' : (k+1)^2 ≤ 4*k^2 := by nlinarith
  have hp : (2 : ℕ)^(4*(T q k-1)) ≤ 2^(T q (k+1)-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold cutoff at h ⊢
  calc
    q^((k+1)^2) ≤ q^(k^2*4) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (q^(k^2))^4 := by rw [pow_mul]
    _ ≤ (2^(T q k-1))^4 := Nat.pow_le_pow_left h _
    _ = 2^(4*(T q k-1)) := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := hp

theorem cutoff_small_step {q k : ℕ} (hq : 3 ≤ q) (hk : 9 ≤ k) (h : cutoff q k) :
    cutoff q (k+1) := by
  let t := T q k
  have hT : (3*t)/2 ≤ T q (k+1) := by
    apply Nat.le_sqrt'.mpr
    have h1 : (3*t)/2*2 ≤ 3*t := Nat.div_mul_le_self _ _
    have h2 : (t:ℕ)^2 ≤ q^k := Nat.sqrt_le' _
    have h3 : ((3*t)/2)^2 * 4 ≤ 9*t^2 := by
      have h := Nat.pow_le_pow_left h1 2
      rw [mul_pow,mul_pow] at h
      nlinarith
    have h4 : q^k*3 ≤ q^(k+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hq
    nlinarith only [h2,h3,h4]
  have hpos : 0<t := T_pos (by omega)
  have hexp : 3*(t-1) ≤ 2*(T q (k+1)-1) := by omega
  have hk' : 2*(k+1)^2 ≤ 3*k^2 := by nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  unfold cutoff at h
  calc
    _ = q^((k+1)^2*2) := by rw [pow_mul]
    _ ≤ q^(k^2*3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (q^(k^2))^3 := by rw [pow_mul]
    _ ≤ (2^(T q k-1))^3 := Nat.pow_le_pow_left h _
    _ = 2^((T q k-1)*3) := by rw [pow_mul]
    _ ≤ 2^((T q (k+1)-1)*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]

theorem cutoff_large {q k : ℕ} (hq : 19 ≤ q) (hk : 2 ≤ k) : cutoff q k := by
  induction k, hk using Nat.le_induction with
  | base => exact cutoff_anchor_large q hq
  | succ _ hk ih => exact cutoff_large_step hq hk ih

theorem cutoff_small {q k : ℕ} (hq : 3 ≤ q) (hk : 9 ≤ k) : cutoff q k := by
  induction k, hk using Nat.le_induction with
  | base => exact cutoff_anchor_small q hq
  | succ _ hk ih => exact cutoff_small_step hq hk ih

theorem sqrt_threshold (t : ℕ) (ht : 7 ≤ t) : (t+1)^2 ≤ 2^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h₀ ih =>
    have hf : (t+2)^2 ≤ 2*(t+1)^2 := by nlinarith
    calc
      _ ≤ 2*(t+1)^2 := hf
      _ ≤ 2*2^(t-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← Nat.pow_succ']; congr 1; omega

#print axioms cutoff_large
#print axioms cutoff_small
end OSP.OrdowskiPomerance

namespace OSP.OrdowskiPomerance

def Ordowski : Prop := ∀ n : ℕ, 1 < n → ∃ r : ℕ, r.Prime ∧ n ∣ r-1 ∧ r < n^2
def LCM (t : ℕ) : ℕ := (Finset.Icc 1 t).lcm id
/-- Divisibility direction of Farhi's 2009 binomial-row LCM identity. -/
def Farhi : Prop := ∀ t j : ℕ, 0 < t → j < t → t * (t-1).choose j ∣ LCM t
def Good (q x : ℕ) : Finset ℕ := (Finset.range x).filter fun r => r.Prime ∧ q∣r-1
theorem mem_good {q x r : ℕ} : r∈Good q x ↔ r<x ∧ r.Prime ∧ q∣r-1 := by
  simp [Good]

theorem lcm_pos (t : ℕ) : 0 < LCM t := by
  unfold LCM
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (by
    intro i hi
    have h := (Finset.mem_Icc.mp hi).1
    change i ≠ 0
    omega))

theorem lcm_lower (farhi : Farhi) {t : ℕ} (ht : 0 < t) :
    2^(t-1) ≤ LCM t := by
  let J := Finset.range t
  let f : ℕ → ℕ := (t-1).choose
  have hn : J.Nonempty := ⟨0, Finset.mem_range.mpr ht⟩
  obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image J f hn
  have hsum : (∑ i ∈ J, f i) = 2^(t-1) := by
    dsimp [J,f]
    nth_rw 1 [show t = (t-1)+1 by omega]
    exact Nat.sum_range_choose _
  have h := Nat.le_of_dvd (lcm_pos t) (farhi t j ht (Finset.mem_range.mp hj))
  rw [← hsum]
  calc
    _ ≤ ∑ _i ∈ J, f j := Finset.sum_le_sum hjmax
    _ = t*f j := by simp [J]
    _ ≤ _ := h

theorem divnorm_pos {q r : ℕ} (hq : 0 < q) (hr : r.Prime) (h : q∣r-1) :
    0 < (r-1)/q := by
  exact Nat.div_pos (Nat.le_of_dvd (by have := hr.two_le; omega) h) hq

theorem ordowski_lcm_product (ord : Ordowski) {q k : ℕ} (hq : 2 ≤ q)
    (hk : 1 ≤ k) (hsmall : (Good q (q^(k+2))).card ≤ k) :
    LCM (T q k) < q^(k^2) := by
  let S := Good q (q^(k+2))
  let f := fun r : ℕ => (r-1)/q
  obtain ⟨p,hpp,hpd,hp⟩ := ord q (by omega)
  have hp' : p < q^(k+2) := hp.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hpm : p ∈ S := mem_good.mpr ⟨hp',hpp,hpd⟩
  have hfd : LCM (T q k) ∣ ∏ r ∈ S, f r := by
    apply Finset.lcm_dvd
    intro d hd
    have hh := Finset.mem_Icc.mp hd
    have hd0 : 0 < d := by omega
    have hqd : 1 < q*d := by
      have hh' := Nat.mul_le_mul_left q hh.1
      omega
    obtain ⟨r,hr,hrd,hrlt⟩ := ord (q*d) hqd
    have hbound : (q*d)^2 ≤ q^(k+2) := by
      rw [mul_pow, pow_add, Nat.mul_comm (q^k) (q^2)]
      exact Nat.mul_le_mul_left _ ((Nat.le_sqrt'.mp hh.2))
    have hrq : q∣r-1 := dvd_trans (dvd_mul_right q d) hrd
    have hrS : r ∈ S := mem_good.mpr ⟨hrlt.trans_le hbound,hr,hrq⟩
    have hdiv : d ∣ f r :=
      (Nat.dvd_div_iff_mul_dvd hrq).mpr hrd
    exact hdiv.trans (Finset.dvd_prod_of_mem f hrS)
  have hfPos (r : ℕ) (hrS : r∈S) : 0 < f r := by
    have hr := mem_good.mp hrS
    exact divnorm_pos (by omega) hr.2.1 hr.2.2
  have hprodPos : 0 < ∏ r ∈ S, f r := Finset.prod_pos hfPos
  have hbound (r : ℕ) (hrS : r∈S) : f r ≤ q^(k+1) := by
    have hh := (mem_good.mp hrS).1
    have ht := Nat.div_mul_cancel (mem_good.mp hrS).2.2
    have hq0 : 0 < q := by omega
    by_contra! hx
    have hf := Nat.mul_lt_mul_of_pos_right hx hq0
    change q^(k+1)*q < (r-1)/q*q at hf
    rw [← pow_succ,ht,show k+1+1=k+2 by omega] at hf
    omega
  have hpF : f p < q := by
    have hf := Nat.div_mul_cancel hpd
    by_contra! hx
    have hhm := Nat.mul_le_mul_right q hx
    change q*q ≤ (p-1)/q*q at hhm
    rw [hf] at hhm
    rw [pow_two] at hp
    omega
  have hC : (S.erase p).card ≤ k-1 := by
    have he := Finset.card_erase_add_one hpm
    change S.card ≤ k at hsmall
    omega
  have hProd1 : (∏ i ∈ S.erase p, f i) ≤ (q^(k+1))^(k-1) := by
    calc
      _ ≤ ∏ _i ∈ S.erase p, q^(k+1) := Finset.prod_le_prod' (fun i hi => hbound i (Finset.mem_of_mem_erase hi))
      _ = (q^(k+1))^((S.erase p).card) := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) hC
  have hpow : q * (q^(k+1))^(k-1) = q^(k^2) := by
    rw [← pow_mul,← pow_succ']
    congr 1
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [hu]
    simp
    ring
  calc
    LCM (T q k) ≤ ∏ r ∈ S, f r := Nat.le_of_dvd hprodPos hfd
    _ = f p * (∏ i ∈ S.erase p, f i) := (Finset.mul_prod_erase _ f hpm).symm
    _ ≤ f p * (q^(k+1))^(k-1) := Nat.mul_le_mul_left _ hProd1
    _ < q * (q^(k+1))^(k-1) := Nat.mul_lt_mul_of_pos_right hpF (by positivity)
    _ = q^(k^2) := hpow

theorem cutoff_one (farhi : Farhi) {q : ℕ} (hq : 29 ≤ q) : q ≤ LCM (T q 1) := by
  let t := T q 1
  have ht : 5 ≤ t := by
    apply Nat.le_sqrt'.mpr
    simpa using (show 5^2 ≤ q by omega)
  have htcomp : q < (t+1)^2 := by
    simpa [t,T] using Nat.lt_succ_sqrt' q
  by_cases ht7 : 7 ≤ t
  · exact htcomp.le.trans ((sqrt_threshold t ht7).trans (lcm_lower farhi (by omega)))
  · have he : t=5 ∨ t=6 := by omega
    have hq' : q ≤ 60 := by nlinarith
    have hL : 60 ≤ LCM t := by
      rcases he with he|he
      · rw [he]; decide
      · rw [he]; decide
    exact hq'.trans hL

#print axioms ordowski_lcm_product
end OSP.OrdowskiPomerance

namespace OSP.OrdowskiPomerance

private theorem no_carry_before_exact_multiple {t j D : ℕ} (ht : 0 < t) (hj : j<t)
    (hD : 1<D) (hdiv : D∣t) :
    j%D+(t-1-j)%D < D := by
  let m := t-1
  have h1 : m+1=t := by omega
  have hm0 : (m+1)%D=0 := by rw [h1]; exact Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hmod := Nat.add_mod m 1 D
  rw [hm0,Nat.mod_eq_of_lt hD] at hmod
  have hmLt := Nat.mod_lt m (by omega : 0<D)
  have hmEq : m%D = D-1 := by
    by_cases hh : m%D+1 < D
    · rw [Nat.mod_eq_of_lt hh] at hmod
      omega
    · omega
  have hjm : j≤m := by omega
  have hadd := Nat.add_mod j (m-j) D
  rw [show j+(m-j)=m by omega,hmEq] at hadd
  change j%D+(m-j)%D < D
  by_contra! hh
  have hl := Nat.mod_lt j (by omega : 0<D)
  have hr := Nat.mod_lt (m-j) (by omega : 0<D)
  rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega : j%D+(m-j)%D-D<D)] at hadd
  omega

theorem farhi_proved : Farhi := by
  intro t j ht hj
  let n := t-1
  let v := t*n.choose j
  have hn : j≤n := by omega
  have ht0 : t≠0 := by omega
  have hchoose := Nat.choose_pos hn
  have hv : v≠0 := Nat.ne_of_gt (Nat.mul_pos ht hchoose)
  apply (Nat.factorization_prime_le_iff_dvd hv (lcm_pos t).ne').mp
  intro p hp
  let e := t.factorization p
  let L := Nat.log p t
  have hLog : Nat.log p n < L+1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega : n≤t))
  have hchoose' := Nat.factorization_choose hp hn hLog
  let A := (Finset.Ico 1 (L+1)).filter (fun i => p^i ≤ j%p^i+(n-j)%p^i)
  have hA : A ⊆ Finset.Ico (e+1) (L+1) := by
    intro i hi
    obtain ⟨hin,hcarry⟩ := Finset.mem_filter.mp hi
    have hi1 := (Finset.mem_Ico.mp hin).1
    have hi2 := (Finset.mem_Ico.mp hin).2
    apply Finset.mem_Ico.mpr
    refine ⟨?_,hi2⟩
    by_contra! hlow
    have hdvd : p^i ∣ t := (hp.pow_dvd_iff_le_factorization ht0).mpr (by omega)
    have hD : 1 < p^i := one_lt_pow' hp.one_lt (by omega)
    exact (not_lt_of_ge hcarry) (no_carry_before_exact_multiple ht hj hD hdvd)
  have hcard := Finset.card_le_card hA
  rw [Nat.card_Ico] at hcard
  have hpowt : p^e ∣ t := (hp.pow_dvd_iff_le_factorization ht0).mpr le_rfl
  have hLt : e ≤ L := Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_dvd ht hpowt)
  have hLP : p^L ∣ LCM t :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
      ⟨Nat.one_le_pow _ _ hp.pos,Nat.pow_log_le_self _ ht0⟩)
  have hLF := (hp.pow_dvd_iff_le_factorization (lcm_pos t).ne').mp hLP
  change v.factorization p ≤ (LCM t).factorization p
  unfold v
  rw [Nat.factorization_mul ht0 hchoose.ne', Finsupp.add_apply, hchoose']
  change e + A.card ≤ (LCM t).factorization p
  omega

#print axioms farhi_proved
end OSP.OrdowskiPomerance

namespace OSP.OrdowskiPomerance

def row : ℕ → List ℕ
  | 2 => [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
  | 3 => [7,13,19,31,37,43,61,67,73]
  | 5 => [11,31,41,61,71,101,131,151,181]
  | 7 => [29,43,71,113,127,197,211,239,281]
  | 11 => [23,67,89,199,331,353,397,419,463]
  | 13 => [53,79,131,157,313,443,521,547,599]
  | 17 => [103,137,239,307,409,443,613,647,919]
  | 19 => [191,229]
  | 23 => [47,139]
  | _ => []

def checkRow (q e : ℕ) : Bool :=
  let l := (row q).take (e-1)
  decide l.Nodup && decide (l.length=e-1) &&
    l.all (fun r => decide (r<q^e ∧ r.Prime ∧ q∣r-1))

theorem exact_table :
    ∀ (q : Fin 24) (e : Fin 11),
      (3 ≤ q.val ∧ q.val.Prime ∧
        (e.val=3 ∨ (q.val≤17 ∧ 4≤e.val ∧ e.val≤10))) →
        checkRow q.val e.val = true := by
  intro q
  fin_cases q <;> decide +kernel

theorem card_of_rowcheck {q e : ℕ} (hh : checkRow q e = true) : e-1 ≤ (Good q (q^e)).card := by
  let l := (row q).take (e-1)
  change (decide l.Nodup && decide (l.length=e-1) &&
      l.all (fun r => decide (r<q^e ∧ r.Prime ∧ q∣r-1))) = true at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hs : l.toFinset ⊆ Good q (q^e) := by
    intro r hr
    exact mem_good.mpr (hh.2 r (List.mem_toFinset.mp hr))
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hh.1.1,hh.1.2] at hc
  exact hc

theorem row_count {q e : ℕ} (hq : 3≤q) (hp : q.Prime) (hq' : q≤23)
    (he : e=3 ∨ (q≤17 ∧ 4≤e ∧ e≤10)) : e-1 ≤ (Good q (q^e)).card := by
  have he' : e<11 := by rcases he with h|h <;> omega
  have hh := exact_table ⟨q,by omega⟩ ⟨e,he'⟩ ⟨hq,hp,he⟩
  exact card_of_rowcheck hh

theorem good_odd_count (ord : Ordowski) (farhi : Farhi) {q e : ℕ}
    (hq : 3≤q) (hp : q.Prime) (he : 0<e) : e-1 ≤ (Good q (q^e)).card := by
  by_cases h1 : e=1
  · simp [h1]
  by_cases h2 : e=2
  · subst e
    obtain ⟨r,hr,hd,hlt⟩ := ord q (by omega)
    exact Finset.card_pos.mpr ⟨r,mem_good.mpr ⟨hlt,hr,hd⟩⟩
  let k := e-2
  have hk : 1≤k := by omega
  have hke : k+2=e := by omega
  have hcontra : q^(k^2) ≤ LCM (T q k) → e-1 ≤ (Good q (q^e)).card := by
    intro hf
    by_contra! hsmall
    have hh : (Good q (q^(k+2))).card ≤ k := by rw [hke]; omega
    exact (not_le_of_gt (ordowski_lcm_product ord (by omega) hk hh)) hf
  have ht := T_pos (q := q) (k := k) (by omega)
  by_cases h3 : e=3
  · by_cases hq29 : 29≤q
    · apply hcontra
      have h : k=1 := by omega
      rw [h]
      simpa using cutoff_one farhi hq29
    · have hq23 : q≤23 := by
        by_contra! hh
        interval_cases q <;> norm_num at hp
      exact row_count hq hp hq23 (Or.inl h3)
  · by_cases hq19 : 19≤q
    · exact hcontra ((cutoff_large hq19 (by omega : 2≤k)).trans (lcm_lower farhi ht))
    · by_cases h9 : 9≤k
      · exact hcontra ((cutoff_small hq h9).trans (lcm_lower farhi ht))
      · have hq17 : q≤17 := by
          by_contra! hh
          have h18 : q=18 := by omega
          subst q
          norm_num at hp
        exact row_count hq hp (by omega) (Or.inr ⟨hq17,by omega,by omega⟩)

#print axioms good_odd_count
end OSP.OrdowskiPomerance

namespace OSP.OrdowskiPomerance

theorem cutoff_two_step {k : ℕ} (hk : 18 ≤ k) (h : cutoff 2 k) :
    cutoff 2 (k+1) := by
  let t := T 2 k
  have hpos : 5 ≤ t := by
    apply Nat.le_sqrt'.mpr
    exact (by decide : 5^2 ≤ 2^18).trans (Nat.pow_le_pow_right (by decide) hk)
  have hT : (4*t+1)/3 ≤ T 2 (k+1) := by
    apply Nat.le_sqrt'.mpr
    have h1 : (4*t+1)/3*3 ≤ 4*t+1 := Nat.div_mul_le_self _ _
    have h2 : t^2 ≤ 2^k := Nat.sqrt_le' _
    have h3 : ((4*t+1)/3)^2 * 9 ≤ (4*t+1)^2 := by
      have h := Nat.pow_le_pow_left h1 2
      rw [mul_pow] at h
      exact h
    have h4 : 2^k*2 = 2^(k+1) := (pow_succ ..).symm
    have h5 : (4*t+1)^2 ≤ 18*t^2 := by nlinarith [show 5* t ≤ t*t from Nat.mul_le_mul_right _ hpos]
    rw [← h4]
    nlinarith only [h2,h3,h5]
  have hexp : 4*(t-1) ≤ 3*(T 2 (k+1)-1) := by omega
  have hk' : 3*(k+1)^2 ≤ 4*k^2 := by nlinarith [show 18*k ≤ k*k from Nat.mul_le_mul_right _ hk]
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ)≠0)).mp
  unfold cutoff at h
  calc
    _ = 2^((k+1)^2*3) := by rw [pow_mul]
    _ ≤ 2^(k^2*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(k^2))^4 := by rw [pow_mul]
    _ ≤ (2^(T 2 k-1))^4 := Nat.pow_le_pow_left h _
    _ = 2^((T 2 k-1)*4) := by rw [pow_mul]
    _ ≤ 2^((T 2 (k+1)-1)*3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]

theorem cutoff_two {k : ℕ} (hk : 18 ≤ k) : cutoff 2 k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have ht : 512 ≤ T 2 18 := Nat.le_sqrt'.mpr (by decide)
    exact (by norm_num1 : 2^(18^2) ≤ 2^511).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | succ _ hk ih => exact cutoff_two_step hk ih

theorem exact_two_table : ∀ e : Fin 20, 0 < e.val → checkRow 2 e.val = true := by decide +kernel

theorem good_two_count_alt (ord : Ordowski) (farhi : Farhi) {e : ℕ} (he : 0<e) :
    e-1 ≤ (Good 2 (2^e)).card := by
  by_cases h : e<20
  · exact card_of_rowcheck (exact_two_table ⟨e,h⟩ he)
  let k := e-2
  have hk : 18≤k := by omega
  have hke : k+2=e := by omega
  by_contra! hsmall
  have hh : (Good 2 (2^(k+2))).card ≤ k := by rw [hke]; omega
  have hl := (cutoff_two hk).trans (lcm_lower farhi (T_pos (by decide)))
  exact (not_le_of_gt (ordowski_lcm_product ord (by decide : 2≤2) (by omega) hh)) hl

#print axioms good_two_count_alt
end OSP.OrdowskiPomerance

namespace OSP.OrdowskiPomerance
theorem good_count (ord : Ordowski) (farhi : Farhi) {q e : ℕ}
    (hq : q.Prime) (he : 0<e) : e-1 ≤ (Good q (q^e)).card := by
  by_cases h : q=2
  · subst q
    exact good_two_count_alt ord farhi he
  · exact good_odd_count ord farhi (by have := hq.two_le; omega) hq he

def primesBelow (P : ℕ) : Finset ℕ := (Finset.range P).filter Nat.Prime
def primePredecessorProduct (P : ℕ) : ℕ := ∏ r ∈ primesBelow P, r*(r-1)

theorem valuation_counting (ord : Ordowski) (farhi : Farhi) 
    {P : ℕ} (hP : P.Prime) : P-1 ∣ primePredecessorProduct P := by
  let prod := primePredecessorProduct P
  have hP2 := hP.two_le
  have hpred : P-1 ≠ 0 := by omega
  have hProd : prod ≠ 0 := by
    apply (Finset.prod_pos ?_).ne'
    intro r hr
    have hpr := (Finset.mem_filter.mp hr).2.two_le
    exact Nat.mul_pos (by omega) (by omega)
  apply (Nat.factorization_prime_le_iff_dvd hpred hProd).mp
  intro q hq
  let e := (P-1).factorization q
  change e ≤ prod.factorization q
  by_cases he0 : e=0
  · simp [he0]
  have he : 0<e := Nat.pos_of_ne_zero he0
  have hpowe : q^e ∣ P-1 := (hq.pow_dvd_iff_le_factorization hpred).mpr le_rfl
  have hPow : q^e ≤ P-1 := Nat.le_of_dvd (by omega) hpowe
  have hqP : q<P := by
    have hh := Nat.pow_le_pow_right hq.pos (show 1≤e by omega)
    rw [pow_one] at hh
    omega
  let S := Good q (q^e)
  have hcard : e-1 ≤ S.card := good_count ord farhi hq he
  have hNot : q∉S := by
    intro hm
    have hh := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) (mem_good.mp hm).2.2
    have := hq.two_le
    omega
  let U := insert q S
  have hU : U ⊆ primesBelow P := by
    intro r hr
    rcases Finset.mem_insert.mp hr with (rfl|hr)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqP,hq⟩
    · obtain ⟨hr1,hr2,_⟩ := mem_good.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr2⟩
  have hdiv : q^U.card ∣ ∏ r ∈ U, r*(r-1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    rcases Finset.mem_insert.mp hr with (rfl|hr)
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (mem_good.mp hr).2.2 _
  have hCU : e ≤ U.card := by
    change e ≤ (insert q S).card
    rw [Finset.card_insert_of_notMem hNot]
    omega
  have h0 : q^e ∣ q^U.card := pow_dvd_pow q hCU
  have h1 : (∏ r ∈ U, r*(r-1)) ∣ prod :=
    Finset.prod_dvd_prod_of_subset U (primesBelow P) (fun r => r*(r-1)) hU
  exact (hq.pow_dvd_iff_le_factorization hProd).mp (h0.trans (hdiv.trans h1))

/-- Exact all-moduli least-prime bound implies the prime-predecessor divisibility
    for every prime P. Farhi's divisibility direction and the q=2 multiplicities
    are proved here; Ordowski is the only hypothesis. -/
theorem ordowski_implies_pomerance (ord : Ordowski) :
    ∀ P : ℕ, P.Prime →
      P-1 ∣ ∏ r ∈ (Finset.range P).filter Nat.Prime, r*(r-1) :=
  fun _ hP => valuation_counting ord farhi_proved hP


/-- Once primes in class 1 are known to exist, the all-moduli existential
    formulation is exactly the bound on the least such prime. No Dirichlet
    premise is used by the final theorem. -/
theorem ordowski_iff_least
    (existence : ∀ n : ℕ, 1<n → ∃ p : ℕ, p.Prime ∧ n∣p-1) :
    Ordowski ↔ ∀ (n : ℕ) (hn : 1<n), Nat.find (existence n hn)<n^2 := by
  constructor
  · intro h n hn
    obtain ⟨r,hr,hd,hlt⟩ := h n hn
    exact (Nat.find_min' (existence n hn) ⟨hr,hd⟩).trans_lt hlt
  · intro h n hn
    have hp := Nat.find_spec (existence n hn)
    exact ⟨_,hp.1,hp.2,h n hn⟩

#print axioms ordowski_iff_least

#print axioms ordowski_implies_pomerance
#print axioms exact_two_table
#print axioms exact_table
end OSP.OrdowskiPomerance
