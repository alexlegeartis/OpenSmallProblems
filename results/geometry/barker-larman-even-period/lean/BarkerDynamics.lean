import BarkerRotation

open Set Function Filter
namespace OSP.Barker
noncomputable section

structure TangentEquation (r : ℝ) (F G : ℝ ≃o ℝ) : Prop where
  r_pos : 0 < r
  F_add : ∀ x, F (x+2*Real.pi) = F x+2*Real.pi
  G_add : ∀ x, G (x+2*Real.pi) = G x+2*Real.pi
  F_disp : ∀ x, x < F x ∧ F x < x+Real.pi
  G_disp : ∀ x, x < G x ∧ G x < x+Real.pi
  equation : ∀ x,
    LiftPair.arm r (F x-x)-LiftPair.arm r (G x-x) =
    LiftPair.arm r (F.symm x-x)-LiftPair.arm r (G.symm x-x)

namespace TangentEquation
variable {r : ℝ} {F G : ℝ ≃o ℝ} (H : TangentEquation r F G)
include H

theorem swap : TangentEquation r G F :=
  ⟨H.r_pos,H.G_add,H.F_add,H.G_disp,H.F_disp,fun x => by linarith [H.equation x]⟩

theorem sign (x : ℝ) : F x < G x ↔ F.symm x < G.symm x := by
  have hF := H.F_disp x
  have hG := H.G_disp x
  have hFi := H.F_disp (F.symm x)
  have hGi := H.G_disp (G.symm x)
  rw [F.apply_symm_apply] at hFi
  rw [G.apply_symm_apply] at hGi
  have hLt (a b : ℝ) (ha : a ∈ Ioo (-Real.pi) Real.pi) (hb : b ∈ Ioo (-Real.pi) Real.pi) :
      LiftPair.arm r a < LiftPair.arm r b ↔ a < b := by
    simp only [LiftPair.arm,mul_lt_mul_iff_right₀ H.r_pos]
    rw [Real.strictMonoOn_tan.lt_iff_lt
      (show a/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ha.1],by linarith [ha.2]⟩)
      (show b/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hb.1],by linarith [hb.2]⟩)]
    constructor <;> intro h <;> linarith
  have h1 := hLt (F x-x) (G x-x)
    ⟨by linarith [hF.1,Real.pi_pos],by linarith [hF.2]⟩
    ⟨by linarith [hG.1,Real.pi_pos],by linarith [hG.2]⟩
  have h2 := hLt (F.symm x-x) (G.symm x-x)
    ⟨by linarith [hFi.2],by linarith [hFi.1,Real.pi_pos]⟩
    ⟨by linarith [hGi.2],by linarith [hGi.1,Real.pi_pos]⟩
  have e := H.equation x
  constructor
  · intro h
    have hh := h1.mpr (show F x-x < G x-x by linarith)
    have hi := h2.mp (show LiftPair.arm r (F.symm x-x) < LiftPair.arm r (G.symm x-x) by linarith)
    linarith
  · intro h
    have hh := h2.mpr (show F.symm x-x < G.symm x-x by linarith)
    have hi := h1.mp (show LiftPair.arm r (F x-x) < LiftPair.arm r (G x-x) by linarith)
    linarith

def liftPair : LiftPair where
  F := F
  G := G
  T := 2*Real.pi
  T_pos := by positivity
  F_add := H.F_add
  G_add := H.G_add
  F_disp x := ⟨(H.F_disp x).1, by linarith [(H.F_disp x).2]⟩
  G_disp x := ⟨(H.G_disp x).1, by linarith [(H.G_disp x).2]⟩
  sign := H.sign
  sign_rev := H.swap.sign

end TangentEquation

theorem reduced_ratio_unique {p q p' q' : ℕ} (hq : 0<q) (hq' : 0<q')
    (hc : p.Coprime q) (hc' : p'.Coprime q')
    (he : (p:ℝ)/q=(p':ℝ)/q') : p=p' ∧ q=q' := by
  have hh : p*q' = p'*q := by
    exact_mod_cast (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0) (by positivity : (q':ℝ) ≠ 0)).mp he
  have h1 : q∣q' := hc.symm.dvd_of_dvd_mul_left (by rw [hh]; exact dvd_mul_left ..)
  have h2 : q'∣q := hc'.symm.dvd_of_dvd_mul_left (by rw [← hh]; exact dvd_mul_left ..)
  have hQ := Nat.dvd_antisymm h1 h2
  subst q'
  exact ⟨Nat.eq_of_mul_eq_mul_right hq hh,rfl⟩

namespace LiftPair
variable (P : LiftPair)

theorem least_gap_orbit {r : ℝ} (hr : 0<r) (hT : P.T=2*Real.pi)
    (hEq : ∀ x, P.gapD r x = arm r (P.F.symm x-x)-arm r (P.G.symm x-x))
    {a b : ℝ} (h : P.IsGap a b) :
    ∃ p q : ℕ, 0<p ∧ 4≤q ∧ Even q ∧ p.Coprime q ∧
      (P.F^[q]) a = a+p*P.T ∧
      (∀ n, 0<n → P.Returns a n → q≤n) := by
  classical
  have hr' := P.gap_recurrence hr hT hEq h
  let q := Nat.find hr'
  obtain ⟨hqp,k,hk⟩ := Nat.find_spec hr'
  have hkp := P.return_sign a hqp hk
  let p := k.toNat
  have he : (p:ℤ)=k := Int.toNat_of_nonneg hkp.le
  have ha : (P.F^[q]) a = a+p*P.T := by
    rw [← Int.cast_natCast,he]
    exact hk
  have hmin (n : ℕ) (hn : 0<n) (hret : P.Returns a n) : q≤n := Nat.find_min' hr' ⟨hn,hret⟩
  have ⟨hev,hfour⟩ := P.least_period_even h hqp ⟨k,hk⟩
  exact ⟨p,q,by omega,hfour,hev,P.coprime_of_least a hqp ha hmin,ha,hmin⟩

end LiftPair

/-- Gap cycles modulo integer multiples of 2π with the same least period;
    both normalized lifted rotation limits agree. -/
theorem tangent_equation_even_period {r : ℝ} {F G : ℝ ≃o ℝ}
    (H : TangentEquation r F G) (hneq : F ≠ G) :
    let P := H.liftPair
    (∃ x, F x = G x) ∧
    (∀ x, F x = G x → F (F x) = G (F x) ∧ F (F.symm x) = G (F.symm x)) ∧
    (∀ x, F x ≠ G x → ∃ a b, P.IsGap a b ∧ x ∈ Ioo a b) ∧
    ∃ p q : ℕ, 0<p ∧ 4≤q ∧ Even q ∧ p.Coprime q ∧
      RotationIs F (2*Real.pi) (p/q) ∧ RotationIs G (2*Real.pi) (p/q) ∧
      ∀ a b, P.IsGap a b →
        (F^[q]) a = a+p*(2*Real.pi) ∧ (F^[q]) b = b+p*(2*Real.pi) ∧
        (G^[q]) a = a+p*(2*Real.pi) ∧ (G^[q]) b = b+p*(2*Real.pi) ∧
        (∀ n, 0<n → P.Returns a n → q≤n) ∧
        (∀ n, 0<n → H.swap.liftPair.Returns a n → q≤n) := by
  classical
  let P := H.liftPair
  have hdis : ∃ x, F x≠G x := by
    by_contra! hh
    exact hneq (OrderIso.ext (funext hh))
  obtain ⟨x,hx⟩ := hdis
  obtain ⟨a,b,hab,-⟩ := P.gap_at hx
  have hEq : ∀ x, P.gapD r x = LiftPair.arm r (P.F.symm x-x)-LiftPair.arm r (P.G.symm x-x) :=
    H.equation
  obtain ⟨p,q,hp,hq,hev,hcop,hret,hmin⟩ :=
    P.least_gap_orbit H.r_pos rfl hEq hab
  have hrF : RotationIs P.F P.T (p/q) := P.rotation_of_period a (by omega : 0<q) hret
  have hrg : (G^[q]) a = a+p*(2*Real.pi) := (P.iter_same hab.2.1 q).1.symm.trans hret
  have hrG : RotationIs G (2*Real.pi) (p/q) :=
    H.swap.liftPair.rotation_of_period a (by omega : 0<q) hrg
  refine ⟨P.coincidence_nonempty,fun x hx => ⟨P.eq_at_F hx,P.inv_invariant hx⟩,
    fun x hx => P.gap_at hx,p,q,hp,hq,hev,hcop,hrF,hrG,?_⟩
  intro c d hcd
  obtain ⟨u,v,hu,hv,he',hc',hret',hmin'⟩ :=
    P.least_gap_orbit H.r_pos rfl hEq hcd
  have hrF' : RotationIs P.F P.T (u/v) :=
    P.rotation_of_period c (by omega : 0<v) hret'
  have he := tendsto_nhds_unique (hrF 0) (hrF' 0)
  obtain ⟨rfl,rfl⟩ := reduced_ratio_unique (by omega : 0<q) (by omega : 0<v) hcop hc' he
  have hb' := P.endpoint_return hcd (n:=q) (k:=(p:ℤ)) (by push_cast; exact hret')
  have hb'' : (F^[q]) d = d+p*(2*Real.pi) := by
    change (P.F^[q]) d = d + p*P.T
    simpa only [Int.cast_natCast] using hb'
  refine ⟨hret',hb'',(P.iter_same hcd.2.1 q).1.symm.trans hret',
    (P.iter_same hcd.2.2.1 q).1.symm.trans hb'',hmin',?_⟩
  intro n hn hR
  obtain ⟨k,hk⟩ := hR
  apply hmin' n hn
  exact ⟨k,(P.iter_same hcd.2.1 n).1.trans hk⟩

#print axioms tangent_equation_even_period
end
end OSP.Barker
