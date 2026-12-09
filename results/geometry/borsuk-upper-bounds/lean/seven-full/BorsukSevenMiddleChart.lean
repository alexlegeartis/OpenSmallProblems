import BorsukSevenUniformPieces
open scoped BigOperators
namespace OSP.Borsuk

structure SevenMidChart (X : Type) where
  r : ℝ
  b : ℝ
  B : ℝ
  az : X → Fin 6 → ℝ
  height : X → ℝ
  minR : 651/1000≤r
  maxR : r^2≤3/7
  b0 : 0≤b
  b1 : b≤1171/10000
  B0 : 0<B
  bEq : 2*r*b=1-2*r^2
  BEq : B^2+b^2=r^2
  ball : ∀ x, energy (az x)+(height x)^2≤r^2
  lens : ∀ x, energy (az x)+(height x)^2 ≤ 1-r^2+2*r*height x

namespace SevenMidChart
variable {X : Type} (C : SevenMidChart X)

noncomputable def horiz (x : X) : ℝ := Real.sqrt (energy (C.az x))

noncomputable def radial (x : X) : ℝ := energy (C.az x)+(C.height x)^2

noncomputable def dist (x y : X) : ℝ := sqDistance (C.az x) (C.az y)+(C.height x-C.height y)^2

noncomputable def upperF (ν : ℝ) (x : X) : ℝ :=
  C.radial x+C.r^2+2*C.height x*C.b+2*ν*C.horiz x*C.B

theorem horiz_nonneg (x : X) : 0≤C.horiz x := Real.sqrt_nonneg _

theorem horiz_energy (x : X) : energy (C.az x)=(C.horiz x)^2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

theorem rad_eq (x : X) : (C.horiz x)^2+(C.height x)^2=C.radial x := by
  rw [← C.horiz_energy]; rfl

theorem hpos_le_r {x : X} (h : 0≤C.height x) : C.height x≤C.r := by
  have hr : 0≤C.r := by linarith only [C.minR]
  have hb := C.ball x
  have he : 0≤energy (C.az x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [hr,h,hb,he]

theorem same_side {x y : X} {ν : ℝ} (hprod : 0≤C.height x*C.height y)
    (hν : 0≤ν) (hν1 : ν≤85/1000)
    (hd : -(ν*C.horiz x*C.horiz y)≤coordinatesDot (C.az x) (C.az y)) :
    C.dist x y≤sevenMidQ := by
  exact seven_same_side_uniform (by linarith only [C.minR]) C.maxR
    (C.horiz_energy x) (C.horiz_energy y) (C.rad_eq x) (C.rad_eq y)
    (C.ball x) (C.ball y) (C.horiz_nonneg x) (C.horiz_nonneg y) hprod hν hν1 hd

theorem mixed_sides {x y : X} {ν : ℝ} (hx : 0≤C.height x) (hy : C.height y≤0)
    (hν : 0≤ν) (hν1 : ν≤85/1000)
    (hf : C.upperF ν x≤sevenMidQ)
    (hd : -(ν*C.horiz x*C.horiz y)≤coordinatesDot (C.az x) (C.az y)) :
    C.dist x y≤sevenMidQ := by
  have hw : (C.horiz y)^2+(-C.height y)^2=C.radial y := by rw [neg_sq,C.rad_eq]
  have hy' : C.radial y≤1-C.r^2-2*C.r*(-C.height y) := by
    dsimp [radial]
    linarith only [C.lens y]
  have hh := seven_below_pole_uniform C.minR C.maxR hx (C.hpos_le_r hx) (neg_nonneg.mpr hy)
    C.b0 C.b1 C.B0 (C.horiz_nonneg x) (C.horiz_nonneg y) hν hν1 C.bEq C.BEq
    (C.horiz_energy x) (C.horiz_energy y) (C.rad_eq x) (C.ball x) hw (C.ball y) hy' hd
    (fun _ => hf)
  simpa only [dist,neg_neg] using hh

end SevenMidChart
#print axioms SevenMidChart.same_side
#print axioms SevenMidChart.mixed_sides
end OSP.Borsuk
