import WeightedSidonPressure
import Mathlib.Data.Nat.Choose.Sum
open Finset BigOperators Filter Topology
namespace OSP.WeightedSidon

noncomputable def binomialAtom (m j : ℕ) (p : ℝ) : ℝ :=
  (m.choose j:ℝ)*p^j*(1-p)^(m-j)

lemma binomial_atoms_total (m : ℕ) (p : ℝ) :
    (∑ j∈range (m+1),binomialAtom m j p)=1 := by
  have h := add_pow p (1-p) m
  have h1 : p+(1-p)=1 := by ring
  rw [h1,one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  unfold binomialAtom
  ring

lemma binomial_atom_nonneg (m j : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p≤1) :
    0≤binomialAtom m j p := by
  unfold binomialAtom
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma binomial_ratio (m j : ℕ) (p : ℝ) (hj : j<m) :
    binomialAtom m (j+1) p*((j:ℝ)+1)*(1-p) =
      binomialAtom m j p*((m:ℝ)-j)*p := by
  have hc : ((m.choose (j+1):ℝ)*((j:ℝ)+1))=(m.choose j:ℝ)*((m:ℝ)-j) := by
    have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq m j)
    push_cast [hj.le] at h
    exact h
  have he : m-j=(m-(j+1))+1 := by omega
  unfold binomialAtom
  rw [pow_succ p,he,pow_succ (1-p)]
  calc
    _ = ((m.choose (j+1):ℝ)*((j:ℝ)+1)) * (p^j*p*(1-p)^(m-(j+1))*(1-p)) := by ring
    _ = _ := by rw [hc]; ring

lemma binomial_mode_rise {m k j : ℕ} (hk0 : 0<k) (hkm : k<m) (hjk : j<k) :
    binomialAtom m j ((k:ℝ)/m) ≤ binomialAtom m (j+1) ((k:ℝ)/m) := by
  let p := (k:ℝ)/m
  have hm : (0:ℝ)<m := by exact_mod_cast hk0.trans hkm
  have hk : (0:ℝ)<k := by exact_mod_cast hk0
  have hp : 0<p := div_pos hk hm
  have hp1 : p<1 := (div_lt_one hm).mpr (by exact_mod_cast hkm)
  have hD : 0<((j:ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hp1)
  have hA : ((j:ℝ)+1)*(1-p)≤((m:ℝ)-j)*p := by
    dsimp [p]
    have hj : (j:ℝ)+1≤k := by exact_mod_cast hjk
    apply (mul_le_mul_iff_right₀ hm).mp
    field_simp
    have h := mul_le_mul_of_nonneg_right hj hm.le
    nlinarith
  have hR := binomial_ratio m j p (hjk.trans hkm)
  have hB := mul_le_mul_of_nonneg_left hA (binomial_atom_nonneg m j hp.le hp1.le)
  change binomialAtom m j p ≤ binomialAtom m (j+1) p
  apply (mul_le_mul_iff_right₀ hD).mp
  nlinarith only [hB,hR]

lemma binomial_mode_fall {m k j : ℕ} (hk0 : 0<k) (hkm : k<m) (hkj : k≤j) :
    binomialAtom m (j+1) ((k:ℝ)/m) ≤ binomialAtom m j ((k:ℝ)/m) := by
  let p := (k:ℝ)/m
  have hm : (0:ℝ)<m := by exact_mod_cast hk0.trans hkm
  have hp : 0<p := div_pos (by exact_mod_cast hk0) hm
  have hp1 : p<1 := (div_lt_one hm).mpr (by exact_mod_cast hkm)
  by_cases hj : j<m
  · have hD : 0<((j:ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hp1)
    have hA : ((m:ℝ)-j)*p≤((j:ℝ)+1)*(1-p) := by
      dsimp [p]
      have h1 : (k:ℝ)≤j := by exact_mod_cast hkj
      have h2 : (k:ℝ)<m := by exact_mod_cast hkm
      apply (mul_le_mul_iff_right₀ hm).mp
      field_simp
      have h := mul_le_mul_of_nonneg_right h1 hm.le
      nlinarith
    have hR := binomial_ratio m j p hj
    have hB := mul_le_mul_of_nonneg_left hA (binomial_atom_nonneg m j hp.le hp1.le)
    change binomialAtom m (j+1) p ≤ binomialAtom m j p
    apply (mul_le_mul_iff_right₀ hD).mp
    nlinarith only [hB,hR]
  · have hz : m<j+1 := by omega
    have hzero : binomialAtom m (j+1) p=0 := by simp [binomialAtom,Nat.choose_eq_zero_of_lt hz]
    change binomialAtom m (j+1) p≤binomialAtom m j p
    rw [hzero]
    exact binomial_atom_nonneg m j hp.le hp1.le

lemma binomial_atom_mode {m k : ℕ} (hk0 : 0<k) (hkm : k<m) (j : ℕ) :
    binomialAtom m j ((k:ℝ)/m) ≤ binomialAtom m k ((k:ℝ)/m) := by
  by_cases h : k≤j
  · have hh : AntitoneOn (fun j => binomialAtom m j ((k:ℝ)/m)) (Set.Ici k) :=
      antitoneOn_nat_Ici_of_succ_le (fun _ hn => binomial_mode_fall hk0 hkm hn)
    exact hh (by change k≤k; exact le_rfl) (by exact h) h
  · have hx (s : ℕ) : j≤s → s≤k →
        binomialAtom m j ((k:ℝ)/m)≤binomialAtom m s ((k:ℝ)/m) := by
      induction s with
      | zero =>
          intro hj _
          have h : j=0 := Nat.eq_zero_of_le_zero hj
          rw [h]
      | succ s ih =>
          intro hs hk
          by_cases he : j=s+1
          · rw [he]
          · exact (ih (by omega) (by omega)).trans
              (binomial_mode_rise hk0 hkm (show s<k by omega))
    exact hx k (by omega) le_rfl

theorem binomial_mode_exact_bounds {m k : ℕ} (hk0 : 0<k) (hkm : k<m) :
    (1/((m:ℝ)+1))≤binomialAtom m k ((k:ℝ)/m) ∧ binomialAtom m k ((k:ℝ)/m)≤1 := by
  let p := (k:ℝ)/m
  have hm : (0:ℝ)<m := by exact_mod_cast hk0.trans hkm
  have hp : 0<p := by positivity
  have hp1 : p≤1 := (div_le_one hm).mpr (by exact_mod_cast hkm.le)
  have htotal := binomial_atoms_total m p
  constructor
  · have h := sum_le_sum (s:=range (m+1)) (fun j _ => binomial_atom_mode hk0 hkm j)
    change (∑ j∈range (m+1),binomialAtom m j p)≤∑ _j∈range (m+1),binomialAtom m k p at h
    rw [htotal,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at h
    apply (div_le_iff₀ (show 0<(m:ℝ)+1 by positivity)).mpr
    simpa [mul_comm] using h
  · have h := Finset.single_le_sum (f:=fun j : ℕ => binomialAtom m j p)
      (fun j _ => binomial_atom_nonneg m j hp.le hp1) (mem_range.mpr (show k<m+1 by omega))
    rwa [htotal] at h

#print axioms binomial_mode_exact_bounds

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p*Real.log p-(1-p)*Real.log (1-p)

theorem binomial_entropy_finite {m k : ℕ} (hm0 : 0<m) (hkm : k≤m) :
    binaryEntropy ((k:ℝ)/m)-Real.log ((m:ℝ)+1)/m ≤ Real.log ((m.choose k:ℕ):ℝ)/m ∧
      Real.log ((m.choose k:ℕ):ℝ)/m ≤ binaryEntropy ((k:ℝ)/m) := by
  have hnno : 0≤Real.log ((m:ℝ)+1)/m := by
    have hh : (0:ℝ)≤m := Nat.cast_nonneg m
    exact div_nonneg (Real.log_nonneg (by linarith)) hh
  by_cases hk : k=0
  · subst k
    simp [binaryEntropy,hnno]
  by_cases he : k=m
  · subst k
    have hn : (m:ℝ)≠0 := by exact_mod_cast hm0.ne'
    simp [binaryEntropy,hn,hnno]
  have hk0 : 0<k := Nat.pos_of_ne_zero hk
  have hlt : k<m := lt_of_le_of_ne hkm he
  let p := (k:ℝ)/m
  have hm : (0:ℝ)<m := by exact_mod_cast hm0
  have hp : 0<p := by positivity
  have hp1 : p<1 := (div_lt_one hm).mpr (by exact_mod_cast hlt)
  have hp' := sub_pos.mpr hp1
  have hch : (0:ℝ)<m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hh : 0<binomialAtom m k p := by unfold binomialAtom; positivity
  have heq : Real.log (binomialAtom m k p) =
      Real.log (m.choose k:ℝ)-(m:ℝ)*binaryEntropy p := by
    unfold binomialAtom binaryEntropy
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hch.ne' (by positivity),
      Real.log_pow,Real.log_pow,Nat.cast_sub hkm]
    have hpEq : (m:ℝ)*p=k := by dsimp [p]; field_simp
    nlinarith only [congrArg (fun x : ℝ => x*Real.log p) hpEq,
      congrArg (fun x : ℝ => x*Real.log (1-p)) hpEq]
  obtain ⟨h1,h2⟩ := binomial_mode_exact_bounds hk0 hlt
  have hL := Real.log_le_log (show 0<1/((m:ℝ)+1) by positivity) h1
  rw [one_div,Real.log_inv,heq] at hL
  have hU := Real.log_le_log hh h2
  rw [Real.log_one,heq] at hU
  change binaryEntropy p-Real.log ((m:ℝ)+1)/m ≤ Real.log (m.choose k:ℝ)/m ∧
    Real.log (m.choose k:ℝ)/m≤binaryEntropy p
  constructor
  · apply (le_div_iff₀ hm).mpr
    have hxy : (Real.log ((m:ℝ)+1)/m)*(m:ℝ) = Real.log ((m:ℝ)+1) := div_mul_cancel₀ _ hm.ne'
    nlinarith only [hL, hxy]
  · apply (div_le_iff₀ hm).mpr
    nlinarith only [hU]

lemma small_log_ratio : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have hSq : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hSq
  have h4 : Tendsto (fun n : ℕ => 4*(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) := by simpa using hI.const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
  · exact Eventually.of_forall (fun n => div_nonneg (Real.log_nonneg (by have hh : (0:ℝ)≤n := Nat.cast_nonneg n; linarith)) (Nat.cast_nonneg n))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hnR : (0:ℝ)<n := by linarith
    have hs : 0<Real.sqrt (n:ℝ) := by positivity
    have hp : (n:ℝ)+1≤(n:ℝ)^2 := by nlinarith [mul_nonneg (show (0:ℝ)≤(n:ℝ)-2 by linarith) (show (0:ℝ)≤n by positivity)]
    have ht := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hp)
    rw [Real.sqrt_sq hnR.le] at ht
    have hlog := (log_bound_double_sqrt (by have hh : (0:ℝ)≤n := Nat.cast_nonneg n; linarith)).trans
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤4))
    calc
      _≤ (4*Real.sqrt (n:ℝ))/n := div_le_div_of_nonneg_right hlog hnR.le
      _ = _ := by nth_rw 2 [←Real.sq_sqrt hnR.le]; field_simp

theorem binomial_entropy_limit (m k : ℕ→ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hm : Tendsto m atTop atTop) (hk : ∀ᶠ n in atTop, k n≤m n)
    (h : Tendsto (fun n => (k n:ℝ)/m n) atTop (𝓝 p)) :
    Tendsto (fun n => Real.log ((m n).choose (k n):ℝ)/m n) atTop (𝓝 (binaryEntropy p)) := by
  have hC : ContinuousAt binaryEntropy p := by
    unfold binaryEntropy
    have hlog : ContinuousAt Real.log p := Real.continuousAt_log hp.ne'
    have hsub : ContinuousAt (fun x : ℝ => 1-x) p := continuousAt_const.sub continuousAt_id
    have hlog' := (Real.continuousAt_log (x:=1-p) (by linarith)).comp hsub
    exact (continuousAt_id.neg.mul hlog).sub (hsub.mul hlog')
  have hs := hC.tendsto.comp h
  have hsm := small_log_ratio.comp hm
  have hlow := hs.sub hsm
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hs
  · filter_upwards [hm.eventually (eventually_ge_atTop (1:ℕ)),hk] with n hmn hkn
    exact (binomial_entropy_finite hmn hkn).1
  · filter_upwards [hm.eventually (eventually_ge_atTop (1:ℕ)),hk] with n hmn hkn
    exact (binomial_entropy_finite hmn hkn).2

#print axioms binomial_entropy_limit
end OSP.WeightedSidon
