import BorsukSevenRadialChart
import BorsukSevenAngularCover

open scoped RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thick_selector {X : Type} (v : X → E7) (e : E7) (he : ‖e‖=1)
    {r b B U : ℝ}
    (hr : 651/1000≤r) (hrU : r≤6576/10000)
    (hb : 2*r*b=1-2*r^2) (hb0 : 0≤b) (hb1 : b≤1171/10000)
    (hB : B^2+b^2=r^2) (hB0 : 0≤B)
    (hball : ∀ x, ‖v x‖≤r)
    (hlens : ∀ x, ‖v x‖^2≤1-r^2+2*r*⟪e,v x⟫)
    (hlower : ∀ x, U≤⟪e,v x⟫ → 0≤⟪e,v x⟫)
    (hjoins : ∀ x z, U≤⟪e,v z⟫ → (U≤⟪e,v x⟫ ∨
       (0<⟪e,v x⟫ ∧ 99999/100000 < ‖v x‖^2+r^2+2*⟪e,v x⟫*b+
        2*(17/200)*‖radialHorizontal e (v x)‖*B)) → ‖v x-v z‖^2≤99999/100000)
    (hwaist : ∀ x z, ⟪e,v x⟫<U → ⟪e,v z⟫<U →
       0<⟪e,v x⟫ → 0<⟪e,v z⟫ →
       99999/100000 < ‖v x‖^2+r^2+2*⟪e,v x⟫*b+2*(17/200)*‖radialHorizontal e (v x)‖*B →
       99999/100000 < ‖v z‖^2+r^2+2*⟪e,v z⟫*b+2*(17/200)*‖radialHorizontal e (v z)‖*B →
       ‖v x-v z‖^2≤99999/100000) :
    StrictCover (fun x z => ‖v x-v z‖^2) 44 := by
  classical
  obtain ⟨az,haz,hazd⟩ := radial_pole_chart e he
  obtain ⟨tag,htag⟩ := from_unit_angular seven_angular_forty_three
  let a (x : X) := ⟪e,v x⟫
  let s (x : X) := ‖radialHorizontal e (v x)‖
  let F (x : X) := ‖v x‖^2+r^2+2*a x*b+2*(17/200)*s x*B
  let q : ℝ := 99999/100000
  let old (l : Fin 43) (x : X) := tag (az (v x))=l ∧ (a x≤0 ∨ F x≤q)
  let cap (x : X) := U≤a x ∨ (a x<U ∧ 0<a x ∧ q<F x)
  have hn : 0≤r := by linarith only [hr]
  have hsa (x : X) : s x≤r := (radial_horizontal_contract he _).trans (hball x)
  have hax (x : X) : |a x|≤r := by
    exact (abs_real_inner_le_norm e (v x)).trans (by simpa [he] using hball x)
  have hrad (x : X) : ‖v x‖^2≤r^2 := (sq_le_sq₀ (norm_nonneg _) hn).2 (hball x)
  have hs (x : X) : s x^2+a x^2=‖v x‖^2 := radial_horizontal_norm_sq he
  have hroot (x : X) : Real.sqrt (energy (az (v x)))=s x := by
    have H : energy (az (v x))=s x^2 := by linarith only [haz (v x),hs x]
    rw [H,Real.sqrt_sq (norm_nonneg _)]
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
      (norm_nonneg _) (norm_nonneg _) (hsa x) (hsa z) (hrad x) (hrad z) hw2 hb hb0 hb1 hB hB0 hw hh
    linarith only [hh0]
  have hold (l : Fin 43) (x z : X) (hx : old l x) (hz : old l z) :
      ‖v x-v z‖^2≤q := by
    have hd0 := htag _ _ (hx.1.trans hz.1.symm)
    rw [hroot x,hroot z] at hd0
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
      exact hop x z hx0.le hz0 (hx.2.resolve_left (not_le.mpr hx0)) hd
    · have hz0 : 0<a z := by
        by_contra! h; exact hside (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hx0) h)
      rw [hsym]
      apply hop z x hz0.le (le_of_not_gt hx0) (hz.2.resolve_left (not_le.mpr hz0))
      rw [←hsym]
      linarith only [hd]
  have hcap (x z : X) (hx : cap x) (hz : cap z) :
      ‖v x-v z‖^2≤q := by
    rcases hx with hx|hx <;> rcases hz with hz|hz
    · exact hjoins x z hz (Or.inl hx)
    · rw [hsym]; exact hjoins z x hx (Or.inr hz.2)
    · exact hjoins x z hz (Or.inr hx.2)
    · exact hwaist x z hx.1 hz.1 hx.2.1 hz.2.1 hx.2.2 hz.2.2
  let color (x : X) : Fin 44 := if cap x then 0 else (tag (az (v x))).succ
  refine ⟨44,le_rfl,color,q,by norm_num [q],?_⟩
  intro x z htagEq
  have hxold (x : X) (hx : ¬cap x) : old (tag (az (v x))) x := by
    refine ⟨rfl,?_⟩
    by_contra! h
    exact hx (Or.inr ⟨lt_of_not_ge (fun hh => hx (Or.inl hh)),h.1,h.2⟩)
  have hbound : ‖v x-v z‖^2≤q := by
    by_cases hx : cap x <;> by_cases hz : cap z
    · exact hcap x z hx hz
    · exact (Fin.succ_ne_zero (tag (az (v z))) (show (0 : Fin 44) = (tag (az (v z))).succ by simpa [color,hx,hz] using htagEq).symm).elim
    · exact (Fin.succ_ne_zero (tag (az (v x))) (show (tag (az (v x))).succ = (0 : Fin 44) by simpa [color,hx,hz] using htagEq)).elim
    · have e : tag (az (v x))=tag (az (v z)) := by simpa [color,hx,hz] using htagEq
      exact hold _ _ _ (hxold x hx) (e ▸ hxold z hz)
  exact hbound

#print axioms seven_thick_selector
end OSP.Borsuk
