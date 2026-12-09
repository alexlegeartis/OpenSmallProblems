import BorsukSevenMiddleChart
open scoped BigOperators
namespace OSP.Borsuk.SevenMidChart
variable {X : Type} (C : SevenMidChart X)

noncomputable def direction (x : X) : Fin 6 → ℝ := sevenAzNormalize (C.az x) (C.horiz x)

def needsMove (x : X) : Prop :=
  0<C.height x ∧ C.height x<454/1000 ∧ sevenMidQ<C.upperF (85/1000) x

def valid (x : X) : Prop :=
  390/1000≤C.height x ∧ 0<C.horiz x ∧
    (∑ i ∈ tails 0, (C.direction x i)^2)≤(715/1000)^2

def old (l : SevenLabel) (x : X) : Prop :=
  C.height x<454/1000 ∧ (C.height x≤0 ∨ C.upperF (85/1000) x≤sevenMidQ) ∧
    (0<C.horiz x → sevenLabelCell l.1 (C.direction x))

def lower (x : X) : Prop := C.needsMove x ∧ C.valid x ∧ C.direction x 0≤0

def cap (x : X) : Prop :=
  454/1000≤C.height x ∨ C.needsMove x ∧ C.valid x ∧ 0<C.direction x 0

theorem dist_comm (x y : X) : C.dist x y=C.dist y x := by
  have hs : sqDistance (C.az x) (C.az y)=sqDistance (C.az y) (C.az x) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold dist
  rw [hs]
  ring

theorem direction_unit {x : X} (h : 0<C.horiz x) : energy (C.direction x)=1 :=
  sevenAzNormalize_energy h (C.horiz_energy x)

theorem lift_dot {x y : X} {ν : ℝ}
    (h : 0<C.horiz x → 0<C.horiz y → -ν≤coordinatesDot (C.direction x) (C.direction y)) :
    -(ν*C.horiz x*C.horiz y)≤coordinatesDot (C.az x) (C.az y) :=
  seven_lift_azimuth_dot (C.horiz_nonneg x) (C.horiz_nonneg y)
    (C.horiz_energy x) (C.horiz_energy y) h

theorem gamma_F {x : X} (hx : 0≤C.height x) (hu : C.height x≤454/1000) :
    C.upperF (68/1000) x≤sevenMidQ := by
  let R := Real.sqrt (3/7)
  have hR : R^2=(3/7:ℝ) := Real.sq_sqrt (by norm_num)
  have hr0 : 0≤C.r := by linarith only [C.minR]
  have hR0 : 0≤R := Real.sqrt_nonneg _
  have hrR : C.r≤R := (sq_le_sq₀ hr0 hR0).mp (C.maxR.trans hR.ge)
  have hBEq : C.B^2=C.r^2-C.b^2 := by linarith only [C.BEq]
  have hh := seven_Fgamma_bound C.minR hrR hR hx (C.ball x) (C.horiz_nonneg x)
    (by rw [add_comm,C.rad_eq]; rfl) C.bEq hBEq C.B0.le hu
  unfold upperF sevenMidQ radial
  nlinarith only [hh]

theorem old_pair {l : SevenLabel} {x y : X} (ox : C.old l x) (oy : C.old l y) :
    C.dist x y ≤ sevenMidQ := by
  have hd := C.lift_dot (x:=x) (y:=y) (ν:=85/1000) fun hx hy => by
    have h := seven_label_cell_pair l (C.direction_unit hx) (C.direction_unit hy) (ox.2.2 hx) (oy.2.2 hy)
    linarith only [h]
  by_cases hprod : 0≤C.height x*C.height y
  · exact C.same_side hprod (by norm_num) (by norm_num) hd
  by_cases hx : 0≤C.height x
  · have hx' : 0<C.height x := by
      rcases hx.eq_or_lt with h|h
      · exact (hprod (by rw [← h,zero_mul])).elim
      · exact h
    have hy : C.height y≤0 := by
      by_contra! h; exact hprod (mul_nonneg hx h.le)
    exact C.mixed_sides hx hy (by norm_num) (by norm_num)
      (ox.2.1.resolve_left (not_le.mpr hx')) hd
  · have hx' : C.height x≤0 := (lt_of_not_ge hx).le
    have hy : 0<C.height y := by
      by_contra! h; exact hprod (mul_nonneg_of_nonpos_of_nonpos hx' h)
    rw [C.dist_comm]
    have hh := C.mixed_sides hy.le hx' (ν:=85/1000) (by norm_num) (by norm_num)
      (oy.2.1.resolve_left (not_le.mpr hy))
    apply hh
    rw [dot_comm_six_tool]
    nlinarith only [hd]

theorem lower_old_pair {x y : X} (lx : C.lower x) (oy : C.old sevenRetainedTag y) :
    C.dist x y ≤ sevenMidQ := by
  have hd := C.lift_dot (x:=x) (y:=y) (ν:=68/1000) fun hx hy => by
    apply seven_middle_vs_retained_dot (C.direction_unit hx) (C.direction_unit hy) lx.2.2 lx.2.1.2.2
    exact oy.2.2 hy
  by_cases hy : 0≤C.height y
  · exact C.same_side (mul_nonneg lx.1.1.le hy) (by norm_num) (by norm_num) hd
  · exact C.mixed_sides lx.1.1.le (le_of_not_ge hy) (by norm_num) (by norm_num)
      (C.gamma_F lx.1.1.le lx.1.2.1.le) hd

theorem two_middle_pair {x y : X} (hx : C.valid x) (hy : C.valid y)
    (h : 0≤C.direction x 0*C.direction y 0) : C.dist x y≤sevenMidQ := by
  have hd := C.lift_dot (x:=x) (y:=y) (ν:=23/1000) fun hx' hy' =>
    seven_same_sign_middle_dot (C.direction_unit hx') (C.direction_unit hy') h hx.2.2 hy.2.2
  exact seven_two_unsafe_uniform hx.1 hy.1 (C.horiz_nonneg x) (C.horiz_nonneg y)
    (C.horiz_energy x) (C.horiz_energy y)
    (by rw [← C.horiz_energy]; exact (C.ball x).trans C.maxR)
    (by rw [← C.horiz_energy]; exact (C.ball y).trans C.maxR) hd

theorem cap_pair {x y : X} (hx : C.cap x) (hy : C.cap y) : C.dist x y≤sevenMidQ := by
  have pair {a b : X} (ha : 390/1000≤C.height a) (hb : 454/1000≤C.height b) :
      C.dist a b≤sevenMidQ :=
    seven_cap_uniform ha hb ((C.ball a).trans C.maxR) ((C.ball b).trans C.maxR)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact pair (by linarith only [hx]) hy
  · rw [C.dist_comm]
    exact pair hy.2.1.1 hx
  · exact pair hx.2.1.1 hy
  · exact C.two_middle_pair hx.2.1 hy.2.1 (mul_nonneg hx.2.2.le hy.2.2.le)

theorem cover_of_unsafe_width (hw : ∀ x, C.needsMove x → C.valid x) :
    StrictCover C.dist 44 := by
  classical
  apply seven_mid_selector C.old C.lower C.cap _ (by norm_num [sevenMidQ])
    (fun _ _ _ => C.old_pair) (fun x y hx hy => by rw [C.dist_comm]; exact C.lower_old_pair hy hx)
    (fun _ _ => C.lower_old_pair) (fun x y hx hy =>
      C.two_middle_pair hx.2.1 hy.2.1 (mul_nonneg_of_nonpos_of_nonpos hx.2.2 hy.2.2))
    (fun _ _ => C.cap_pair)
  intro x
  by_cases hHigh : 454/1000 ≤ C.height x
  · exact Or.inl (Or.inl hHigh)
  have hlt : C.height x<454/1000 := lt_of_not_ge hHigh
  by_cases h : C.needsMove x
  · by_cases hsign : C.direction x 0≤0
    · exact Or.inr (Or.inl ⟨h,hw x h,hsign⟩)
    · exact Or.inl (Or.inr ⟨h,hw x h,lt_of_not_ge hsign⟩)
  have hOK : C.height x≤0 ∨ C.upperF (85/1000) x≤sevenMidQ := by
    by_contra! hn
    exact h ⟨hn.1,hlt,hn.2⟩
  refine Or.inr (Or.inr ?_)
  by_cases hr : 0<C.horiz x
  · obtain ⟨l,hl⟩ := seven_label_cover (C.direction_unit hr)
    exact ⟨l,hlt,hOK,fun _ => hl⟩
  · exact ⟨sevenRetainedTag,hlt,hOK,fun h' => (hr h').elim⟩

#print axioms cover_of_unsafe_width
end OSP.Borsuk.SevenMidChart
