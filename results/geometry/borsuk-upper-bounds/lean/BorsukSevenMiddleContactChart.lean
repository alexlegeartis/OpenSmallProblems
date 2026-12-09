import BorsukSevenMiddleAssembly
import BorsukSevenUnsafeHeight
open scoped BigOperators
namespace OSP.Borsuk

theorem SevenMidChart.cover_of_contact_projection {X : Type} (C : SevenMidChart X)
    {w : Fin 7 → ℝ} {p : Fin 7 → Fin 7 → ℝ} {e : Fin 7 → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hW : ∑ j,w j = 1)
    (hc : ∀ k, (∑ j,w j*p j k) = 0)
    (hp : ∀ j, energy (p j)=C.r^2)
    (hDist : ∀ j k, sqDistance (p j) (p k)≤1)
    (hmax : ∀ j, w j≤w 0)
    (he : ∀ j, coordinatesDot e (p j)=0)
    (proj : ∀ t : X, ∃ (x z a : Fin 7 → ℝ) (ξ : ℝ),
      energy x=C.radial t ∧ (∀ j, sqDistance x (p j)≤1) ∧
      (∀ k, x k = C.height t/C.r*p 0 k + ξ*e k + z k) ∧
      z=(fun k => ∑ j,a j*p j k) ∧ coordinatesDot z (p 0)=0 ∧
      energy z = ∑ j ∈ tails 0, (C.az t j)^2) :
    StrictCover C.dist 44 := by
  classical
  have hr : 0<C.r := by linarith only [C.minR]
  have hlo : 1/7 ≤ 1-2*C.r^2 := by linarith only [C.maxR]
  have hhi : 1-2*C.r^2 ≤ 381/2500 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr C.minR) (show 0≤C.r+651/1000 by positivity)]
  let D (i j : Fin 7) := if i=j then 0 else 1-sqDistance (p i) (p j)
  have hD : ∀ i j, 0≤D i j := by
    intro i j
    by_cases h : i=j
    · simp [D,h]
    · simpa [D,h] using sub_nonneg.mpr (hDist i j)
  have hsym (i j : Fin 7) : D i j=D j i := by
    by_cases h : i=j
    · subst j; rfl
    · simp only [D, if_neg h, if_neg (Ne.symm h), sqDistance]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨i, _, hmi⟩ := Finset.exists_min_image Finset.univ w (Finset.univ_nonempty : (Finset.univ : Finset (Fin 7)).Nonempty)
  have hmin (j : Fin 7) : w i≤w j := hmi j (Finset.mem_univ j)
  have hq := seven_contact_weight_lower hw hW hmin hD (fun j => by simp [D]) hsym
    (seven_contact_weight_rows hW hc hp) hlo hhi
  have hB : C.B^2=C.r^2-C.b^2 := by linarith only [C.BEq]
  apply C.cover_of_unsafe_width
  intro t ht
  obtain ⟨x,z,a,ξ,hx,hxd,hrep,hz,hz0,haz⟩ := proj t
  have hs0 := C.horiz_nonneg t
  have hball := C.ball t
  have hrad := C.rad_eq t
  have huF : 1-1/100000 < C.radial t+C.r^2+2*C.height t*C.b+
    2*(85/1000)*C.B*C.horiz t := by
    have h := ht.2.2
    unfold sevenMidQ SevenMidChart.upperF at h
    linarith only [h]
  have hs : 0<C.horiz t := by
    by_contra! hs'
    have hzero : C.horiz t=0 := le_antisymm hs' hs0
    rw [hzero] at hrad huF
    have hb := mul_le_mul ht.2.1.le C.b1 C.b0 (by norm_num)
    have hh := mul_nonneg (sub_nonneg.mpr ht.2.1.le)
      (show 0≤C.height t+454/1000 by linarith only [ht.1])
    nlinarith only [hrad,huF,hb,hh,C.maxR]
  let A := C.height t
  let S := C.horiz t
  let L := C.radial t
  let u := ((1-L-C.r^2)/2-A*C.b)/S
  let h := (A/(2*C.r))/S
  have hu : S*u=(1-L-C.r^2)/2-A*C.b := by dsimp [u]; field_simp [show S≠0 from hs.ne']
  have hh : S*h=A/(2*C.r) := by dsimp [h]; field_simp [show S≠0 from hs.ne']
  have hLS : A^2+S^2=L := by rw [add_comm]; exact hrad
  have H := seven_unsafe_cutoffs C.minR C.maxR hhi ht.1.le ht.2.1.le (C.hpos_le_r ht.1.le)
    hball hs0 hLS C.bEq hB C.B0.le huF hu hh
  have hR : (Real.sqrt (3/7))^2=(3/7:ℝ) := Real.sq_sqrt (by norm_num)
  have hrR : C.r≤Real.sqrt (3/7) := (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp (C.maxR.trans hR.ge)
  have hheight := seven_unsafe_height C.minR hrR hR ht.1.le hball hs0 hLS C.bEq hB C.B0.le huF
  have hub : S*u=(1-energy x-C.r^2)/2-A*(1-2*C.r^2)/(2*C.r) := by
    rw [hx,hu]
    have hE := C.bEq
    field_simp [hr.ne']
    linear_combination -A*hE
  have hwidth := seven_lens_width hr hs hw hW hc hp hDist hxd hmin hmax hlo hhi hq.le
    hrep he hz hz0 hub hh H.2.2.2.2.1 H.2.2.2.2.2 H.2.2.1 H.2.2.2.1
  refine ⟨hheight.le,hs,?_⟩
  unfold SevenMidChart.direction sevenAzNormalize
  have hsum : (∑ j ∈ tails 0, ((C.horiz t)⁻¹ * C.az t j)^2) =
    ((C.horiz t)⁻¹)^2 * energy z := by
    rw [haz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hm := mul_le_mul_of_nonneg_left hwidth.le (sq_nonneg S⁻¹)
  have hprod : (S⁻¹)^2 * ((715/1000)^2 * S^2) = (715/1000)^2 := by field_simp [show S≠0 from hs.ne']
  exact hm.trans_eq hprod

#print axioms SevenMidChart.cover_of_contact_projection
end OSP.Borsuk
