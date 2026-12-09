import PaleyBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
open Filter Topology
namespace OSP.Paley

theorem eventually_log_pow_le_rpow (D : ℝ) (_D0 : 0 < D) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, D*(Real.log x)^n ≤ x^r := by
  have hn : 0 < r/((n:ℝ)+1) := by positivity
  have hh := (isLittleO_log_rpow_atTop hn).bound (show 0 < (1:ℝ) by norm_num)
  filter_upwards [hh, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hn).eventually_ge_atTop D] with x h h1 hD
  have hx : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg h1
  simp only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (Real.rpow_nonneg hx _), one_mul] at h
  have hP := pow_le_pow_left₀ hl h n
  have he : x^((r/((n:ℝ)+1))*n+(r/((n:ℝ)+1))) = x^r := by
    congr 1
    have hnp : 0 < (n:ℝ)+1 := by positivity
    field_simp
  calc
    _ ≤ x^(r/((n:ℝ)+1))*(x^(r/((n:ℝ)+1)))^n :=
      mul_le_mul hD hP (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, ← Real.rpow_add (by linarith : 0 < x),he]

theorem even_log_bound {x : ℝ} (hx : 1 ≤ x) {R : ℕ}
    (hR : Real.log x/(2*Real.log 2) ≤ (R:ℝ)) :
    x*(1/2)^R ≤ x^(1/2:ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (div_le_iff₀ (show 0 < 2*Real.log 2 by positivity)).mp hR
  have h₀ : 0 < x := by linarith
  have h₂ : (1/2:ℝ)^R ≤ x^(-(1/2):ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),
      Real.rpow_def_of_pos h₀, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ x*x^(-(1/2):ℝ) := mul_le_mul_of_nonneg_left h₂ h₀.le
    _ = _ := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add h₀]
      norm_num

#print axioms eventually_log_pow_le_rpow
#print axioms even_log_bound
end OSP.Paley

namespace OSP.Paley

theorem eventually_select_cutoffs {c U : ℝ} (hc : 0 < c) (hU : 0 ≤ U) :
    ∀ᶠ x : ℝ in atTop, ∀ a W : ℝ,
      c ≤ (Real.log (Real.log x))*a → 1 ≤ W →
      Real.log W ≤ U*Real.log x/Real.log (Real.log x) →
      ∃ L R : ℕ, 32 ≤ L ∧ 2 ≤ (L:ℝ)^2*a ∧
        (L:ℝ)^2 ≤ (33+2/c)^2*Real.log x ∧
        (R:ℝ) ≤ (1+1/(2*Real.log 2))*Real.log x ∧
        x*(1/2)^R ≤ x^(1/2:ℝ) ∧ W^L ≤ x^(1/8:ℝ) := by
  let D := (32:ℝ)+2/c
  have hD : 32 ≤ D := by dsimp [D]; linarith [show 0 ≤ 2/c by positivity]
  have hDp : 0 < D := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hd.eventually_ge_atTop (max 1 ((8*(D+1)*U)^2)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1:ℝ)]
    with x hs hV hx a W ha hW hWlog
  let z := Real.log (Real.log x)
  have hz : 0 < z := by dsimp [z]; linarith [le_max_left (1:ℝ) ((8*(D+1)*U)^2)]
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hs
  have hza : z*a ≥ c := ha
  have hap : 0 < a := by nlinarith
  have hroot : (Real.sqrt z)^2 = z := Real.sq_sqrt hz.le
  have hroot1 : 1 ≤ Real.sqrt z := by nlinarith [Real.sqrt_nonneg z]
  have hrootp : 0 < Real.sqrt z := by linarith
  let L : ℕ := ⌈D*Real.sqrt z⌉₊
  let R : ℕ := ⌈Real.log x/(2*Real.log 2)⌉₊
  have hLb : D*Real.sqrt z ≤ (L:ℝ) := Nat.le_ceil _
  have hLu : (L:ℝ) ≤ (D+1)*Real.sqrt z := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ D*Real.sqrt z by positivity)
    dsimp only [L]
    linarith
  have hL₀ : 32 ≤ L := by
    have hh := (le_mul_of_one_le_right hDp.le hroot1).trans hLb
    exact_mod_cast hD.trans hh
  have hLa : 2 ≤ (L:ℝ)^2*a := by
    have hDC : 2 ≤ D*c := by
      dsimp only [D]
      have hh := (div_mul_cancel₀ (2:ℝ) hc.ne')
      linarith only [hh, show 0 ≤ 32*c by positivity]
    have hDDC : 2 ≤ D^2*c := hDC.trans (by
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ D by linarith) (show 0 ≤ D*c by positivity)
      nlinarith only [h])
    have hL2 := pow_le_pow_left₀ (show 0 ≤ D*Real.sqrt z by positivity) hLb 2
    rw [mul_pow,hroot] at hL2
    exact hDDC.trans ((mul_le_mul_of_nonneg_left hza (show 0 ≤ D^2 by positivity)).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hL2 hap.le))
  have hRbot : Real.log x/(2*Real.log 2) ≤ (R:ℝ) := Nat.le_ceil _
  have hRtop : (R:ℝ) ≤ (1+1/(2*Real.log 2))*Real.log x := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.log x/(2*Real.log 2) by positivity)
    dsimp only [R]
    linarith [show Real.log x/(2*Real.log 2) = 1/(2*Real.log 2)*Real.log x by ring]
  have hzV : z ≤ Real.log x := (Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)).trans (by linarith)
  have hLq : (L:ℝ)^2 ≤ (33+2/c)^2*Real.log x := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (L:ℝ) by positivity) hLu 2
    rw [mul_pow,hroot] at hh
    have he : D+1=33+2/c := by dsimp [D]; ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hzV (by positivity))
  refine ⟨L,R,hL₀,hLa,hLq,hRtop,even_log_bound hx hRbot,?_⟩
  have hsq : (8*(D+1)*U)^2 ≤ z := (le_max_right _ _).trans hs
  have hsmall : 8*(D+1)*U ≤ Real.sqrt z := by
    nlinarith [mul_nonneg (show 0 ≤ 8*(D+1)*U by positivity) (Real.sqrt_nonneg z)]
  have hprod : (L:ℝ)*Real.log W ≤ Real.log x/8 := by
    have hwg := mul_le_mul_of_nonneg_left hWlog (show 0 ≤ (L:ℝ) by positivity)
    have hwg' := (le_div_iff₀ hz).mp (show (L:ℝ)*Real.log W ≤ ((L:ℝ)*U*Real.log x)/z by
      simpa [mul_div_assoc,mul_assoc] using hwg)
    have hmul := mul_le_mul_of_nonneg_right hLu (show 0 ≤ 8*U by positivity)
    have hh := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg z)
    have hv : (L:ℝ)*(8*U) ≤ z := by nlinarith only [hmul,hh,hroot]
    have hp := mul_le_mul_of_nonneg_right hv (show 0 ≤ Real.log x by linarith)
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).2 (by
      apply le_of_mul_le_mul_right _ hz
      nlinarith only [hwg',hp])
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < W),
    Real.rpow_def_of_pos (by linarith : 0 < x)]
  apply Real.exp_le_exp.mpr
  linarith

#print axioms eventually_select_cutoffs
end OSP.Paley

namespace OSP.Paley

theorem unscale {z a c x D t : ℝ} (hz : 0 < z) (h : c^2 ≤ a^2*z^2)
    (hx : 0 ≤ x) (hD : 0 ≤ D) (ht : t*z^2 ≤ D*x*c^2) :
    t ≤ D*x*a^2 := by
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ D*x by positivity)
  exact le_of_mul_le_mul_right (by linarith only [h₁,ht]) (by positivity : 0 < z^2)

theorem eventually_numeric_budgets {c U K ε : ℝ} (hc : 0 < c) (hU : 0 ≤ U)
    (hK : 0 < K) (hε : ε < 1/2) :
    ∀ᶠ x : ℝ in atTop, ∀ a W : ℝ,
      c ≤ Real.log (Real.log x)*a → 1 ≤ W →
      Real.log W ≤ U*Real.log x/Real.log (Real.log x) →
      ∃ L R : ℕ,
        32 ≤ L ∧ 2 ≤ (L:ℝ)^2*a ∧
        2 ≤ x*a^2 ∧
        (L:ℝ)*(K*L*x^(1/2:ℝ)*W^L) ≤ x*a^2/64 ∧
        (K*x^(1/2:ℝ))*(R:ℝ)^2 ≤ x*a^2/2 ∧
        ((⌊x^ε⌋₊:ℕ):ℝ)*(x*(1/2)^R+K*x^(1/2:ℝ)*R) ≤ x*a^2 := by
  let D := (33:ℝ)+2/c
  let J := (1:ℝ)+1/(2*Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hcd : 0 < c^2 := by positivity
  have hMass := eventually_log_pow_le_rpow (2/c^2) (by positivity) 2 (by norm_num : (0:ℝ)<1)
  have hE := eventually_log_pow_le_rpow (64*K*D^2/c^2) (by positivity) 3 (by norm_num : (0:ℝ)<3/8)
  have hM := eventually_log_pow_le_rpow (2*K*J^2/c^2) (by positivity) 4 (by norm_num : (0:ℝ)<1/2)
  have hC := eventually_log_pow_le_rpow ((1+K*J)/c^2) (by positivity) 3 (sub_pos.mpr hε)
  have hL := eventually_select_cutoffs hc hU
  have hzF := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1:ℝ)
  filter_upwards [hMass,hE,hM,hC,hL,hzF,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with x hmass he hm hC hL hz1 hv1 hx a W ha hW hlogW
  obtain ⟨L,R,hL₀,hLa,hLu,hRu,hRhalf,hWu⟩ := hL a W ha hW hlogW
  let z := Real.log (Real.log x)
  let v := Real.log x
  have hz : 0 < z := by change 1 ≤ z at hz1; linarith
  have hp : 0 < x := by linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hza : c ≤ z*a := ha
  have hab : c^2 ≤ a^2*z^2 := by nlinarith [pow_le_pow_left₀ hc.le hza 2]
  have hzv : z ≤ v := (Real.log_le_sub_one_of_pos hv).trans (by linarith)
  have hzv2 : z^2 ≤ v^2 := pow_le_pow_left₀ hz.le hzv 2
  have hv0 : 0 ≤ v := hv.le
  let E := K*L*x^(1/2:ℝ)*W^L
  let H := K*x^(1/2:ℝ)
  let C : ℕ := ⌊x^ε⌋₊
  refine ⟨L,R,hL₀,hLa,?_,?_,?_,?_⟩
  · have hzv' := mul_le_mul_of_nonneg_left hzv2 (show 0 ≤ 2/c^2 by positivity)
    have hh := (div_le_iff₀ hcd).mp (show (2*z^2)/c^2 ≤ x by
      simpa [div_mul_eq_mul_div] using hzv'.trans (by simpa only [Real.rpow_one] using hmass))
    simpa only [one_mul] using unscale hz hab hp.le (by norm_num : (0:ℝ) ≤ 1) (by linarith : 2*z^2 ≤ (1:ℝ)*x*c^2)
  · have hV : (L:ℝ)^2*z^2 ≤ D^2*v^3 := by
      calc
        _ ≤ (D^2*v)*v^2 :=
          mul_le_mul hLu hzv2 (by positivity) (by positivity)
        _ = _ := by ring
    have hS : x^(1/2:ℝ)*W^L ≤ x^(5/8:ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hWu (Real.rpow_nonneg hp.le (1/2:ℝ))
      rw [← Real.rpow_add hp] at hh
      rw [show (1/2:ℝ)+1/8=5/8 by norm_num] at hh
      exact hh
    have hscaled : ((L:ℝ)*E)*z^2 ≤ (1/64:ℝ)*x*c^2 := by
      calc
        _ = K*((L:ℝ)^2*z^2)*(x^(1/2:ℝ)*W^L) := by dsimp [E]; ring
        _ ≤ (K*(D^2*v^3))*x^(5/8:ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV hK.le) hS (by positivity) (by positivity)
        _ ≤ ((1/64:ℝ)*c^2*x^(3/8:ℝ))*x^(5/8:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
          have hh := (div_le_iff₀ hcd).mp (show (64*K*D^2*v^3)/c^2 ≤ x^(3/8:ℝ) by
            simpa [div_mul_eq_mul_div] using he)
          linarith only [hh]
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hp]
          norm_num
          ring
    have hh := unscale hz hab hp.le (show 0 ≤ (1/64:ℝ) by norm_num) hscaled
    change (L:ℝ)*E ≤ x*a^2/64
    linarith only [hh]
  · have hRV : (R:ℝ)^2*z^2 ≤ J^2*v^4 := by
      have hR2 := pow_le_pow_left₀ (show 0 ≤ (R:ℝ) by positivity) hRu 2
      calc
        _ ≤ (J*v)^2*v^2 :=
          mul_le_mul hR2 hzv2 (by positivity) (by positivity)
        _ = _ := by ring
    have hscaled : (H*(R:ℝ)^2)*z^2 ≤ (1/2:ℝ)*x*c^2 := by
      calc
        _ = (K*((R:ℝ)^2*z^2))*x^(1/2:ℝ) := by dsimp [H]; ring
        _ ≤ (K*(J^2*v^4))*x^(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRV hK.le) (by positivity)
        _ ≤ ((1/2:ℝ)*c^2*x^(1/2:ℝ))*x^(1/2:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hh := (div_le_iff₀ hcd).mp (show (2*K*J^2*v^4)/c^2 ≤ x^(1/2:ℝ) by
            simpa [div_mul_eq_mul_div] using hm)
          linarith only [hh]
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hp]
          norm_num
          ring
    have hh := unscale hz hab hp.le (show 0 ≤ (1/2:ℝ) by norm_num) hscaled
    change H*(R:ℝ)^2 ≤ x*a^2/2
    linarith only [hh]
  · have hCu : (C:ℝ) ≤ x^ε := Nat.floor_le (by positivity)
    have hR' : 1+K*(R:ℝ) ≤ (1+K*J)*v := by
      nlinarith only [mul_le_mul_of_nonneg_left hRu hK.le, hv1]
    have hRV : (1+K*(R:ℝ))*z^2 ≤ (1+K*J)*v^3 := by
      calc
        _ ≤ ((1+K*J)*v)*v^2 :=
          mul_le_mul hR' hzv2 (by positivity) (by positivity)
        _ = _ := by ring
    have hZ : (x*(1/2)^R+H*R)*z^2 ≤ x^(1/2:ℝ)*((1+K*J)*v^3) := by
      have he : x*(1/2)^R+H*R ≤ x^(1/2:ℝ)*(1+K*R) := by
        dsimp [H]
        linarith only [hRhalf]
      calc
        _ ≤ (x^(1/2:ℝ)*(1+K*R))*z^2 := mul_le_mul_of_nonneg_right he (by positivity)
        _ = x^(1/2:ℝ)*((1+K*R)*z^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRV (by positivity)
    have hscaled : ((C:ℝ)*(x*(1/2)^R+H*R))*z^2 ≤ (1:ℝ)*x*c^2 := by
      calc
        _ ≤ x^ε*(x^(1/2:ℝ)*((1+K*J)*v^3)) := by
          rw [mul_assoc]
          exact mul_le_mul hCu hZ (by positivity) (by positivity)
        _ ≤ x^ε*(x^(1/2:ℝ)*(x^(1/2-ε)*c^2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_iff₀ hcd).mp (by simpa [div_mul_eq_mul_div] using hC)
        _ = _ := by
          rw [← mul_assoc (x^(1/2:ℝ)), ← mul_assoc, ← mul_assoc]
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          have he : ε+1/2+(1/2-ε)=1 := by ring
          rw [he,Real.rpow_one,one_mul]
    simpa only [one_mul] using unscale hz hab hp.le (by norm_num : (0:ℝ) ≤ 1) hscaled

#print axioms eventually_numeric_budgets
end OSP.Paley
