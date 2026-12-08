import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Set
namespace OSP.Pach

abbrev Plane := ℝ × ℝ

noncomputable def circlePoint (a : ℝ) : Plane := (Real.cos a, Real.sin a)

def unitSite (z : Plane) : Prop := z.1^2+z.2^2=1

def PinBary (p a b c : Plane) (x y z : ℝ) : Prop :=
  x+y+z=1 ∧ p.1=x*a.1+y*b.1+z*c.1 ∧ p.2=x*a.2+y*b.2+z*c.2

def ClosedPin (p a b c : Plane) : Prop :=
  ∃ x y z : ℝ, 0≤x ∧ 0≤y ∧ 0≤z ∧ PinBary p a b c x y z

def StrictPin (p a b c : Plane) : Prop :=
  ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ PinBary p a b c x y z

def ShortArc (Y : Set Plane) : Prop :=
  ∃ t : ℝ, Y ⊆ circlePoint '' Icc t (t + Real.pi/3)

def chordLine (a b p : Plane) : Prop :=
  ∃ t : ℝ, p.1=a.1+t*(b.1-a.1) ∧ p.2=a.2+t*(b.2-a.2)

theorem circlePoint_unit (a : ℝ) : unitSite (circlePoint a) := by
  exact Real.cos_sq_add_sin_sq a

theorem strictPin_closedPin {p a b c : Plane} (h : StrictPin p a b c) : ClosedPin p a b c := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := h
  exact ⟨x,y,z,hx.le,hy.le,hz.le,h⟩

end OSP.Pach
