import BorsukSevenPlacement
import BorsukJungBound
open scoped BigOperators
namespace OSP.Borsuk
noncomputable def lassakPoleVector {m : ℕ} (r : ℝ) (i : Fin (m+1)) : ℝ := if i=Fin.last m then r else 0

theorem lassak_pole_apply_tail {m : ℕ} (r : ℝ) (i : Fin m) : lassakPoleVector r i.castSucc=0 := by
  unfold lassakPoleVector
  rw [if_neg (Fin.castSucc_ne_last i)]

theorem lassak_pole_apply_last {m : ℕ} (r : ℝ) : lassakPoleVector r (Fin.last m)=r := by
  unfold lassakPoleVector
  rw [if_pos rfl]

theorem lassak_pole_energy {m : ℕ} (r : ℝ) : energy (lassakPoleVector (m := m) r)=r^2 := by
  rw [energy,Fin.sum_univ_castSucc]
  simp only [lassak_pole_apply_tail,lassak_pole_apply_last,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_add]

theorem lassak_place_from_farthest {m : ℕ} {A : Set (Fin (m+1) → ℝ)} {c p : Fin (m+1) → ℝ} {r R : ℝ}
    (hr : 0≤r) (hr' : r≤R)
    (hc : ∀ x∈A, sqDistance x c≤r^2)
    (hp : sqDistance p c=r^2)
    (hD : ∀ x∈A, sqDistance x p≤1) :
    ∃ f : A → {z : (Fin m → ℝ)×ℝ // InLens R z},
      ∀ x y : A, sqDistance x.1 y.1 = lensDist (f x).1 (f y).1 := by
  let l := Fin.last m
  let w (i : Fin (m+1)) := p i-c i
  let v (i : Fin (m+1)) := w i-lassakPoleVector r i
  let H (x : Fin (m+1) → ℝ) := houseCoord v (fun i=>x i-c i)
  let F (x : Fin (m+1) → ℝ) : (Fin m → ℝ)×ℝ := (fun i => H x i.castSucc,H x l+(R-r))
  have hW : energy w=energy (lassakPoleVector r) := hp.trans (lassak_pole_energy (m := m) r).symm
  have hH : H p=lassakPoleVector r := house_maps_pole w (lassakPoleVector r) hW
  have hHd (x y : Fin (m+1) → ℝ) : sqDistance (H x) (H y)=sqDistance x y := by
    change sqDistance (houseCoord v (fun i=>x i-c i)) (houseCoord v (fun i=>y i-c i))=_
    rw [house_distance]
    simp only [sqDistance,sub_sub_sub_cancel_right]
  have hHe (x : Fin (m+1) → ℝ) : energy (H x)=sqDistance x c := house_energy v _
  have hsplit (x : Fin (m+1) → ℝ) : energy (H x)=energy (F x).1+(H x l)^2 := by
    rw [energy,Fin.sum_univ_castSucc]; rfl
  have hmem (x : A) : InLens R (F x.1) := by
    have hQ := hc x.1 x.2
    have hL : (H x.1 l)^2≤energy (H x.1) := Finset.single_le_sum (fun i _=>sq_nonneg (H x.1 i)) (Finset.mem_univ l)
    rw [hHe] at hL
    have hl : H x.1 l≤r := (abs_le_of_sq_le_sq' (hL.trans hQ) hr).2
    have h := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hl)
    constructor
    · change energy (F x.1).1+(H x.1 l+(R-r))^2≤R^2
      nlinarith only [h,hsplit x.1,hHe x.1,hQ]
    · have hh := hHd x.1 p
      rw [hH,sqDistance,Fin.sum_univ_castSucc] at hh
      have hh' : energy (F x.1).1+(H x.1 l-r)^2=sqDistance x.1 p := by
        simpa only [F,l,lassak_pole_apply_tail,lassak_pole_apply_last,energy,sub_zero] using hh
      change energy (F x.1).1+(H x.1 l+(R-r)-R)^2≤1
      nlinarith only [hh',hD x.1 x.2]
  let f (x : A) : {z : (Fin m → ℝ)×ℝ // InLens R z} := ⟨F x.1,hmem x⟩
  refine ⟨f,?_⟩
  intro x y
  have h := hHd x.1 y.1
  rw [sqDistance,Fin.sum_univ_castSucc] at h
  exact (show lensDist (f x).1 (f y).1=sqDistance x.1 y.1 from by
    simpa [f,F,l,lensDist,sqDistance,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using h).symm

#print axioms lassak_place_from_farthest
end OSP.Borsuk
