import WeightedSidonTiltShape
open Finset BigOperators
namespace OSP.WeightedSidon

lemma widthMax_unique_has_gap {a : ℕ} {c C : ℝ} (hc : 0<c)
    (hmax : WidthMaximum c C a)
    (hun : ∀ b : ℕ, 0<b → b≠a → widthScore b c<C) :
    ∃ g : ℝ, 0<g ∧ ∀ m : ℕ, 0<m → m≠a → widthScore m c≤C-g := by
  classical
  have hC : 0<C := by
    have ha : (0:ℝ)<a := by exact_mod_cast hmax.1
    rw [hmax.2.1,widthScore]
    exact div_pos (Real.log_pos (by have h := mul_pos ha hc; linarith)) (by positivity)
  let D := 4*Real.sqrt (Real.sqrt (1+c))
  have hb : 0<C/2 := by positivity
  obtain ⟨A,hA⟩ := exists_nat_gt ((D/(C/2))^4)
  have ht (m : ℕ) (hm : 0<m) (hA' : A<m) : widthScore m c<C/2 := by
    have hA'' : (A:ℝ)<m := by exact_mod_cast hA'
    have hsa : 0<Real.sqrt (Real.sqrt (m:ℝ)) := by positivity
    have hs2 : (Real.sqrt (Real.sqrt (m:ℝ)))^4=(m:ℝ) := by
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg m)]
    have hp : D/(C/2)<Real.sqrt (Real.sqrt (m:ℝ)) := by
      by_contra! hh
      have hz := pow_le_pow_left₀ hsa.le hh 4
      rw [hs2] at hz
      exact (hA.trans hA'').not_ge hz
    have hD : D/Real.sqrt (Real.sqrt (m:ℝ))<C/2 := by
      rw [div_lt_iff₀ hsa]
      rw [div_lt_iff₀ hb] at hp
      simpa [mul_comm] using hp
    exact (widthScore_upper_decay m hm c c hc le_rfl).trans_lt hD
  let S := (Finset.Icc (1:ℕ) A).erase a
  by_cases hS : S.Nonempty
  · obtain ⟨m,hm,hmm⟩ := exists_max_image S (fun m => widthScore m c) hS
    have h1 := mem_erase.mp hm
    have hLt := hun m (mem_Icc.mp h1.2).1 h1.1
    let g := min (C/2) (C-widthScore m c)
    have hg : 0<g := lt_min hb (sub_pos.mpr hLt)
    refine ⟨g,hg,?_⟩
    intro t ht0 hta
    by_cases hh : t≤A
    · have h := hmm t (mem_erase.mpr ⟨hta,mem_Icc.mpr ⟨ht0,hh⟩⟩)
      have hg' : g≤C-widthScore m c := min_le_right .. 
      linarith
    · have h := ht t ht0 (lt_of_not_ge hh)
      have hg' : g≤C/2 := min_le_left ..
      linarith
  · refine ⟨C/2,hb,?_⟩
    intro t ht0 hta
    have hh : A<t := by
      by_contra! hh
      exact hS ⟨t,mem_erase.mpr ⟨hta,mem_Icc.mpr ⟨ht0,hh⟩⟩⟩
    have hz := ht t ht0 hh
    linarith

noncomputable def typicalCoeff (c : ℝ) (a : ℕ) : ℝ :=
  c*Real.sqrt a/(1+(a:ℝ)*c)

lemma band_value (l b x : ℤ) : band l b x=0 ∨ band l b x=1 := by
  unfold band
  split <;> simp

lemma tilt_log_change_le {P : Finset ℕ} {c h : ℝ} (hc : 0<c) (l b : ℤ) :
    Real.log (1+∑ x∈P,siteTilt c h l b x) ≤ Real.log (1+(P.card:ℝ)*c)+|h| := by
  have hp (x : ℕ) : siteTilt c h l b x ≤ c*Real.exp |h| := by
    unfold siteTilt
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
    rcases band_value l b x with h0|h1
    · rw [h0,mul_zero]
      exact abs_nonneg _
    · rw [h1,mul_one]
      exact le_abs_self _
  have hsum := sum_le_sum (s:=P) (fun x _ => hp x)
  rw [sum_const,nsmul_eq_mul] at hsum
  have hex : 1≤Real.exp |h| := by simpa using Real.exp_le_exp.mpr (abs_nonneg h)
  have h1 : 0<1+∑ x∈P,siteTilt c h l b x := by
    have hh := sum_nonneg (s:=P) (fun x _ => (siteTilt_pos c h l b hc x).le)
    linarith
  have hh : 1+∑ x∈P,siteTilt c h l b x≤(1+(P.card:ℝ)*c)*Real.exp |h| := by
    nlinarith
  have hlog := Real.log_le_log h1 hh
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp] at hlog
  exact hlog

lemma tilt_matching_width_log {P : Finset ℕ} {c h : ℝ} (hc : 0<c) (hh : |h|≤1) (l b : ℤ) :
    Real.log (1+∑ x∈P,siteTilt c h l b x) ≤
      Real.log (1+(P.card:ℝ)*c) + (c*countBand (band l b) P/(1+(P.card:ℝ)*c))*h+h^2 := by
  let m := (P.card:ℝ)
  let r := (countBand (band l b) P:ℝ)
  have hm : 0≤m := Nat.cast_nonneg _
  have hr : 0≤r := Nat.cast_nonneg _
  have hrm : r≤m := by
    have hz : countBand (band l b) P ≤ P.card := card_filter_le _ _
    dsimp [r,m]
    exact_mod_cast hz
  let D := 1+m*c
  have hD : 0<D := by dsimp [D]; positivity
  let q := c*r/D
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := by dsimp [q]; rw [div_le_iff₀ hD]; dsimp [D]; nlinarith
  have ht : 1+∑ x∈P,siteTilt c h l b x=D*(1+q*(Real.exp h-1)) := by
    rw [tilted_part_sum]
    change 1+c*(m+r*(Real.exp h-1))=D*(1+q*(Real.exp h-1))
    dsimp [q]
    field_simp
    dsimp [D]
    ring
  have hP : 0<1+q*(Real.exp h-1) := by
    have hpos : 0<1+∑ x∈P,siteTilt c h l b x := by
      have ht := sum_nonneg (s:=P) (fun x _ => (siteTilt_pos c h l b hc x).le)
      linarith
    rw [ht] at hpos
    exact pos_of_mul_pos_right hpos hD.le
  have hlog := Real.log_le_sub_one_of_pos hP
  have hex := (le_abs_self (Real.exp h-1-h)).trans (Real.norm_exp_sub_one_sub_id_le
    (show ‖h‖≤1 by simpa [Real.norm_eq_abs] using hh))
  rw [Real.norm_eq_abs,sq_abs] at hex
  have hp := mul_le_mul_of_nonneg_left (show Real.exp h-1≤h+h^2 by linarith) hq
  have hq2 := mul_le_mul_of_nonneg_right hq1 (sq_nonneg h)
  rw [ht,Real.log_mul hD.ne' hP.ne']
  change _ ≤ Real.log D+q*h+h^2
  nlinarith

#print axioms tilt_matching_width_log

theorem unique_width_part_envelope {a : ℕ} {c C : ℝ} (hc : 0<c)
    (hmax : WidthMaximum c C a)
    (hun : ∀ b : ℕ, 0<b → b≠a → widthScore b c<C) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h : ℝ, |h|≤h₀ →
      ∀ (P : Finset ℕ), P.Nonempty → ∀ l b : ℤ,
        Real.log (1+∑ x∈P,siteTilt c h l b x) ≤
          (C+h^2)*Real.sqrt P.card + (h*typicalCoeff c a)*
            ((countBand (band l b) P:ℝ)/Real.sqrt P.card) := by
  classical
  obtain ⟨g,hg,hgap⟩ := widthMax_unique_has_gap hc hmax hun
  let T := typicalCoeff c a
  have hT : 0≤T := by dsimp [T,typicalCoeff]; positivity
  let h₀ := min 1 (g/(1+T))
  have hh₀ : 0<h₀ := lt_min zero_lt_one (div_pos hg (by linarith))
  refine ⟨h₀,hh₀,?_⟩
  intro h hh P hP l b
  have hh1 : |h|≤1 := hh.trans (min_le_left ..)
  have hhh : |h| *(1+T)≤g := (le_div_iff₀ (by linarith)).mp (hh.trans (min_le_right ..))
  let m := P.card
  let r := countBand (band l b) P
  have hrm' : r≤m := card_filter_le _ _
  have hrm : (r:ℝ)≤m := by exact_mod_cast hrm'
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg _
  have hm : 0<m := card_pos.mpr hP
  let v := Real.sqrt (m:ℝ)
  have hv : 0<v := by dsimp [v]; exact Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hv2 : v^2=(m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hvm : 1≤v := by
    have h : (1:ℝ)≤m := by exact_mod_cast hm
    simpa [v] using Real.sqrt_le_sqrt h
  have rdiv : (r:ℝ)/v≤v := (div_le_iff₀ hv).mpr (by nlinarith)
  change _≤(C+h^2)*v+(h*T)*((r:ℝ)/v)
  by_cases hma : m=a
  · have hlog := tilt_matching_width_log hc hh1 l b (P:=P)
    change _≤Real.log (1+(m:ℝ)*c)+(c*(r:ℝ)/(1+(m:ℝ)*c))*h+h^2 at hlog
    have ht : C*v=Real.log (1+(m:ℝ)*c) := by
      rw [hmax.2.1,widthScore,←hma]
      change Real.log (1+(m:ℝ)*c)/v*v=_
      field_simp
    have he : (h*T)*((r:ℝ)/v)=(c*(r:ℝ)/(1+(m:ℝ)*c))*h := by
      dsimp only [T,typicalCoeff]
      rw [←hma]
      change h*(c*v/(1+(m:ℝ)*c))*((r:ℝ)/v)=_
      have hhD : 0<1+(m:ℝ)*c := by positivity
      field_simp
    have hp := mul_le_mul_of_nonneg_left hvm (sq_nonneg h)
    rw [he]
    linarith
  · have hlog := tilt_log_change_le (P:=P) (h:=h) hc l b
    have hgap' := hgap m hm hma
    rw [widthScore,div_le_iff₀ hv] at hgap'
    change _≤Real.log (1+(m:ℝ)*c)+|h| at hlog
    have hmul : |h|+|h| *T*v≤g*v := by
      calc
        _≤ |h| *v+|h| *T*v := by nlinarith [mul_le_mul_of_nonneg_left hvm (abs_nonneg h)]
        _ = |h| *(1+T)*v := by ring
        _ ≤ g*v := mul_le_mul_of_nonneg_right hhh hv.le
    have hlo : -(|h| *T*v)≤(h*T)*((r:ℝ)/v) := by
      have h1 := mul_le_mul_of_nonneg_right (neg_abs_le h) (mul_nonneg hT (div_nonneg hr0 hv.le))
      have h2 := mul_le_mul_of_nonneg_left rdiv (mul_nonneg (abs_nonneg h) hT)
      nlinarith
    have he : 0≤h^2*v := mul_nonneg (sq_nonneg h) hv.le
    nlinarith

#print axioms unique_width_part_envelope
end OSP.WeightedSidon
