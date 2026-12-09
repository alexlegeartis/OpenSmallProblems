import BorsukSevenHighChart

open scoped BigOperators
namespace OSP.Borsuk.SevenHighChart
variable {X : Type} (C : SevenHighChart X)

noncomputable def direction (x : X) : Fin 6 → ℝ := sevenAzNormalize (C.az x) (C.horiz x)
def old (l : SevenLabel) (x : X) : Prop :=
  C.height x < 4331/10000 ∧ (C.height x≤0 ∨ C.upperF (85/1000) x≤sevenMidQ) ∧
    (0<C.horiz x → sevenLabelCell l.1 (C.direction x))
def cap (x : X) : Prop := 4331/10000≤C.height x

theorem direction_unit {x : X} (h : 0<C.horiz x) : energy (C.direction x)=1 :=
  sevenAzNormalize_energy h (C.horiz_energy x)

theorem old_pair {l : SevenLabel} {x y : X} (ox : C.old l x) (oy : C.old l y) :
    C.dist x y≤sevenMidQ := by
  have hd : -((85/1000)*C.horiz x*C.horiz y)≤coordinatesDot (C.az x) (C.az y) := by
    apply seven_lift_azimuth_dot (C.horiz_nonneg x) (C.horiz_nonneg y)
      (C.horiz_energy x) (C.horiz_energy y)
    intro hx hy
    have h := seven_label_cell_pair l (C.direction_unit hx) (C.direction_unit hy) (ox.2.2 hx) (oy.2.2 hy)
    change -(85/1000:ℝ)≤coordinatesDot (C.direction x) (C.direction y)
    linarith only [h]
  by_cases hprod : 0≤C.height x*C.height y
  · exact C.same_pair hprod hd
  by_cases hx : 0≤C.height x
  · have hx' : 0<C.height x := by
      rcases hx.eq_or_lt with h|h
      · exact (hprod (by rw [← h, zero_mul])).elim
      · exact h
    have hy : C.height y≤0 := by
      by_contra! h
      exact hprod (mul_nonneg hx h.le)
    exact C.mixed_pair hx hy (ox.2.1.resolve_left (not_le.mpr hx')) hd
  · have hx' : C.height x≤0 := (lt_of_not_ge hx).le
    have hy : 0<C.height y := by
      by_contra! h
      exact hprod (mul_nonneg_of_nonpos_of_nonpos hx' h)
    rw [C.dist_comm]
    apply C.mixed_pair hy.le hx' (oy.2.1.resolve_left (not_le.mpr hy))
    rw [dot_comm_six_tool]
    nlinarith only [hd]

theorem cover_of_safe (hSafe : ∀ x, 0≤C.height x → C.height x<4331/10000 →
      C.upperF (85/1000) x≤sevenMidQ) :
    StrictCover C.dist 44 := by
  classical
  apply seven_mid_selector C.old (fun _ => False) C.cap _ (by norm_num [sevenMidQ])
    (fun _ _ _ => C.old_pair) (fun _ _ _ h => h.elim) (fun _ _ h _ => h.elim)
    (fun _ _ h _ => h.elim) (fun x y hx hy => C.cap_pair (x:=x) (y:=y) hx hy)
  intro x
  by_cases hh : 4331/10000≤C.height x
  · exact Or.inl hh
  have hlt := lt_of_not_ge hh
  have hax : C.height x≤0 ∨ C.upperF (85/1000) x≤sevenMidQ := by
    by_cases h : 0≤C.height x
    · exact Or.inr (hSafe x h hlt)
    · exact Or.inl (le_of_not_ge h)
  refine Or.inr (Or.inr ?_)
  by_cases hz : 0<C.horiz x
  · obtain ⟨l,hl⟩ := seven_label_cover (C.direction_unit hz)
    exact ⟨l,hlt,hax,fun _ => hl⟩
  · exact ⟨sevenRetainedTag,hlt,hax,fun h => (hz h).elim⟩

theorem cover_of_contact_projection {w : Fin 8 → ℝ} {p : Fin 8 → Fin 7 → ℝ}
    (hw : ∀ j, 0 < w j) (hW : ∑ j,w j=1) (hc : ∀ k,∑ j,w j*p j k=0)
    (hp : ∀ j,energy (p j)=C.r^2) (hDist : ∀ j k,sqDistance (p j) (p k)≤1)
    (hmax : ∀ j,w j≤w 0)
    (proj : ∀ t : X, ∃ (x z : Fin 7 → ℝ) (a : Fin 8 → ℝ),
      energy x=C.radial t ∧ (∀ j,sqDistance x (p j)≤1) ∧
      (∀ k,x k=C.height t/C.r*p 0 k+z k) ∧
      z=(fun k=>∑ j,a j*p j k) ∧ coordinatesDot z (p 0)=0 ∧
      energy z=(C.horiz t)^2) :
    StrictCover C.dist 44 := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ w
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
  have hmin (j : Fin 8) := hi j (Finset.mem_univ j)
  apply C.cover_of_safe
  intro t ht ht'
  obtain ⟨x,z,a,hx,hxd,hrep,hz,hz0,ha⟩ := proj t
  have hB : C.B^2=C.r^2-C.b^2 := by linarith only [C.BEq]
  have H := eight_no_unsafe_below_cap (b:=C.b) (B:=C.B) C.minR C.maxR
    (fun j => (hw j).le) hW hc hp hDist hxd hmin hmax (hw i) hrep hz hz0
    ht ht'.le (by rw [hx]; exact C.radial_le t) (C.horiz_nonneg t) ha
    (by rw [hx,add_comm]; exact C.rad_eq t) C.bEq hB (by linarith only [C.B0])
  unfold upperF sevenMidQ
  rw [hx] at H
  linarith only [H]

#print axioms cover_of_contact_projection
end OSP.Borsuk.SevenHighChart
