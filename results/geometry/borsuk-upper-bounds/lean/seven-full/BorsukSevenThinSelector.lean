import BorsukSevenThinCapJoin
import BorsukSevenThinNegativePhysical
import BorsukSevenThinOrientedChart

open scoped RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT rowU)

theorem seven_thin_selector {X : Type} (v : X → E7) (e f : E7)
    (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0) (i : Fin 14)
    {r B : ℝ} (hr : 651/1000≤r) (hR : r≤rowRHi i)
    (hB : B^2=r^2-(1/(2*r)-r)^2) (hB0 : 0≤B)
    (hball : ∀ x, ‖v x‖≤r)
    (hlens : ∀ x, ‖v x‖^2≤1-r^2+2*r*⟪e,v x⟫)
    (hUnsafe : ∀ x, 0≤⟪e,v x⟫ → ⟪e,v x⟫≤rowU i →
      99999/100000<‖v x‖^2+r^2+2*⟪e,v x⟫*(1/(2*r)-r)+
      2*(17/200)*‖radialHorizontal e (v x)‖*B →
      0<‖radialHorizontal e (v x)‖ ∧ (rowT i:ℝ)≤⟪e,v x⟫ ∧
      (⟪f,v x⟫/‖radialHorizontal e (v x)‖ < -(rowJ i:ℝ) ∨
        (rowC i:ℝ)<⟪f,v x⟫/‖radialHorizontal e (v x)‖)) :
    StrictCover (fun x z => ‖v x-v z‖^2) 44 := by
  classical
  obtain ⟨az,hfirst,hE,haz,hazd⟩ := thin_oriented_pole_chart e f he hf hef
  let a (x : X) := ⟪e,v x⟫
  let s (x : X) := ‖radialHorizontal e (v x)‖
  let dir (x : X) := sevenAzNormalize (az (v x)) (s x)
  let b : ℝ := 1/(2*r)-r
  let q : ℝ := 99999/100000
  let F (x : X) := ‖v x‖^2+r^2+2*a x*b+2*(17/200)*s x*B
  let old (l : SevenLabel) (x : X) := a x<rowU i ∧ (a x≤0 ∨ F x≤q) ∧
    (0<s x → sevenLabelCell l.1 (dir x))
  let low (x : X) := 0<s x ∧ (rowT i:ℝ)≤a x ∧ a x≤rowU i ∧
    ⟪f,v x⟫/s x ≤ -(rowJ i:ℝ)
  let pos (x : X) := 0<s x ∧ (rowT i:ℝ)≤a x ∧ (rowC i:ℝ)≤⟪f,v x⟫/s x
  let cap (x : X) := (rowU i:ℝ)≤a x ∨ pos x
  have hr0 : 0<r := by linarith only [hr]
  have hrR : (rowRHi i:ℝ)≤6576/10000 := by fin_cases i <;> norm_num [rowRHi,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hrU := hR.trans hrR
  obtain ⟨hb0,hb1⟩ := OSP.Borsuk.ThickCertificate.box_b_nonneg_le hr hrU
  have hb : 2*r*b=1-2*r^2 := by dsimp [b]; field_simp [hr0.ne']
  have hBB : B^2+b^2=r^2 := by dsimp [b]; linarith only [hB]
  have hn : 0≤r := by linarith only [hr]
  have hsa (x : X) : s x≤r := (radial_horizontal_contract he _).trans (hball x)
  have hax (x : X) : |a x|≤r := by
    exact (abs_real_inner_le_norm e (v x)).trans (by simpa [he] using hball x)
  have hrad (x : X) : ‖v x‖^2≤r^2 := (sq_le_sq₀ (norm_nonneg _) hn).2 (hball x)
  have hs (x : X) : s x^2+a x^2=‖v x‖^2 := radial_horizontal_norm_sq he
  have hformula (x z : X) :
      ‖v x-v z‖^2 = ‖v x‖^2+‖v z‖^2-2*a x*a z-2*coordinatesDot (az (v x)) (az (v z)) := by
    rw [←hazd _ _,sqDistance_split]
    linarith only [haz (v x),haz (v z)]
  have hsym (x z : X) : ‖v x-v z‖^2=‖v z-v x‖^2 := by rw [norm_sub_rev]
  have hop (x z : X) (hx : 0≤a x) (hz : a z≤0) (hh : F x≤q)
      (hd : ‖v x-v z‖^2≤‖v x‖^2+‖v z‖^2-2*a x*a z+2*(17/200)*s x*s z) :
      ‖v x-v z‖^2≤q := by
    apply hd.trans
    have hxa := (abs_le.mp (hax x)).2
    have hza : -a z≤r := by linarith only [(abs_le.mp (hax z)).1]
    have hw2 : ‖v z‖^2≤1-r^2-2*r*(-a z) := by linarith only [hlens z]
    have hw : s z^2+(-a z)^2=‖v z‖^2 := by simpa using hs z
    have hh0 : ‖v x‖^2+‖v z‖^2+2*a x*(-a z)+2*(17/200)*s x*s z≤q :=
      middle_mixed_from_safe hr hrU hx hxa (neg_nonneg.mpr hz) hza
      (norm_nonneg _) (norm_nonneg _) (hsa x) (hsa z) (hrad x) (hrad z) hw2 hb hb0 hb1 hBB hB0 hw hh
    linarith only [hh0]
  have hold (l : SevenLabel) (x z : X) (hx : old l x) (hz : old l z) :
      ‖v x-v z‖^2≤q := by
    have hd0 := seven_lift_azimuth_dot (ν := (17/200:ℝ))
      (norm_nonneg _) (norm_nonneg _) (hE (v x)) (hE (v z)) (fun hs ht =>
        seven_label_cell_pair l (sevenAzNormalize_energy hs (hE (v x)))
          (sevenAzNormalize_energy ht (hE (v z))) (hx.2.2 hs) (hz.2.2 ht))
    have hd : ‖v x-v z‖^2≤‖v x‖^2+‖v z‖^2-2*a x*a z+2*(17/200)*s x*s z := by
      rw [hformula]
      linarith only [hd0]
    by_cases hside : 0≤a x*a z
    · have hp := mul_le_mul (hsa x) (hsa z) (norm_nonneg _) hn
      have hr2 := (sq_le_sq₀ hn (by norm_num : (0:ℝ)≤6576/10000)).2 hrU
      dsimp [q]
      nlinarith only [hd,hrad x,hrad z,hp,hr2,hside]
    by_cases hx0 : 0<a x
    · have hz0 : a z≤0 := by by_contra! h; exact hside (mul_nonneg hx0.le h.le)
      exact hop x z hx0.le hz0 (hx.2.1.resolve_left (not_le.mpr hx0)) hd
    · have hz0 : 0<a z := by
        by_contra! h; exact hside (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hx0) h)
      rw [hsym]
      apply hop z x hz0.le (le_of_not_gt hx0) (hz.2.1.resolve_left (not_le.mpr hz0))
      rw [←hsym]
      linarith only [hd]
  have hlowOld (x z : X) (hx : low x) (hz : old sevenRetainedTag z) :
      ‖v x-v z‖^2≤q := by
    exact thin_negative_old_physical i he hr hR (hball x) (hball z) (hlens z)
      hx.2.1 hx.2.2.1 hx.1 az hfirst hE hazd hB hB0 hx.2.2.2 hz.2.2
  have hlowLow (x z : X) (hx : low x) (hz : low z) : ‖v x-v z‖^2≤q :=
    thin_same_physical i he hn hR (hball x) (hball z) hx.2.1 hz.2.1 hx.1 hz.1 az hfirst hE hazd
      (Or.inr ⟨hx.2.2.2,hz.2.2.2⟩)
  have hcap (x z : X) (hx : cap x) (hz : cap z) : ‖v x-v z‖^2≤q := by
    rcases hx with hx|hx <;> rcases hz with hz|hz
    · exact thin_cap_join_high_high i he hn hR hx hz (hball x) (hball z)
    · rw [hsym]
      exact thin_cap_join i he hn hR hz.2.1 hx (hball z) (hball x)
    · exact thin_cap_join i he hn hR hx.2.1 hz (hball x) (hball z)
    · exact thin_same_physical i he hn hR (hball x) (hball z) hx.2.1 hz.2.1 hx.1 hz.1 az hfirst hE hazd
        (Or.inl ⟨hx.2.2,hz.2.2⟩)
  apply seven_mid_selector old low cap _ (by norm_num [q]) hold
    (fun x z hx hz => by rw [hsym]; exact hlowOld z x hz hx) hlowOld hlowLow hcap
  intro x
  by_cases hhi : (rowU i:ℝ)≤a x
  · exact Or.inl (Or.inl hhi)
  have hlt := lt_of_not_ge hhi
  by_cases safe : a x≤0 ∨ F x≤q
  · by_cases hpos : 0<s x
    · obtain ⟨l,hl⟩ := seven_label_cover (sevenAzNormalize_energy hpos (hE (v x)))
      exact Or.inr (Or.inr ⟨l,hlt,safe,fun _ => hl⟩)
    · exact Or.inr (Or.inr ⟨sevenRetainedTag,hlt,safe,fun h => (hpos h).elim⟩)
  have hh := not_or.mp safe
  obtain ⟨hs0,ht,ha|ha⟩ := hUnsafe x (lt_of_not_ge hh.1).le hlt.le (lt_of_not_ge hh.2)
  · exact Or.inr (Or.inl ⟨hs0,ht,hlt.le,ha.le⟩)
  · exact Or.inl (Or.inr ⟨hs0,ht,ha.le⟩)

#print axioms seven_thin_selector
end OSP.Borsuk.ThinCertificate
