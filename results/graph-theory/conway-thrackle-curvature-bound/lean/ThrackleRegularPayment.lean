import ThrackleModes
import ThracklePayments

namespace OSP.Thrackle
namespace Ribbon
namespace ChartSystem
open scoped BigOperators
open scoped Classical
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F} (P : R.ChartSystem T)

noncomputable def c12 (t : T) : Fin 3 × Fin 4 ≃ ZMod (R.len (P.1 t)) := by
  let q : Fin 3 × Fin 4 → ZMod (R.len (P.1 t)) :=
    fun a => (P.2 t).start + (↑(4*a.1.val+a.2.val) : ZMod (R.len (P.1 t)))
  letI : NeZero (R.len (P.1 t)) := ⟨by rw [(P.2 t).length]; decide⟩
  apply Equiv.ofBijective q
  refine (Fintype.bijective_iff_injective_and_card q).mpr ⟨?_, by simp [Fintype.card_prod,ZMod.card,(P.2 t).length]⟩
  intro a b he
  have hlt (a : Fin 3 × Fin 4) : 4*a.1.val+a.2.val < R.len (P.1 t) := by
    rw [(P.2 t).length]
    have := a.1.isLt
    have := a.2.isLt
    omega
  have eq := congrArg ZMod.val (add_left_cancel he)
  rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at eq
  have ha := a.2.isLt
  have hb := b.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem sum_over_chart (t : T) (f : R.Side → ℚ) :
    letI : NeZero (R.len (P.1 t)) := ⟨(R.positive _).ne'⟩
    (∑ k : ZMod (R.len (P.1 t)), f ⟨P.1 t,k⟩)
      = ∑ j : Fin 3, (f (P.run (t,j) 0) + f (P.run (t,j) 1) +
          f (P.gap (t,j) 0) + f (P.gap (t,j) 1)) := by
  letI : NeZero (R.len (P.1 t)) := ⟨(R.positive _).ne'⟩
  rw [← (P.c12 t).sum_comp (fun k => f ⟨P.1 t,k⟩),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_four]
  rfl

noncomputable def highAngle (s : R.Side) : ℚ :=
  if 4 ≤ G.degree (R.vertex s.1 s.2) then 1 else 0

theorem regular_Q_eq [Fintype F] (hE : ∀ t, Function.Injective (R.edge (P.1 t))) (t : T) :
    R.faceQ (P.1 t) =
      ∑ j : Fin 3, (R.angleWeight (P.run (t,j) 1) + R.angleWeight (P.gap (t,j) 1)) := by
  rw [faceQ,P.sum_over_chart]
  apply Finset.sum_congr rfl
  intro j _
  have hg : R.angleWeight (P.gap (t,j) 0) = 0 :=
    R.angleWeight_zero _ (P.end_degree_ne_two hE (t,j) 0)
  have hr : R.angleWeight (P.run (t,j) 0) = 0 := by
    let s : Dart T := (t,j+2)
    have hNext : nextCorner s = (t,j) := by fin_cases j <;> rfl
    have hh : P.endSector s 1 = P.run (t,j) 0 := by
      change R.nextSide (P.gap s 1) = _
      rw [P.next_gap_run,hNext]
    exact (congrArg (fun d => R.angleWeight d = 0) hh).mp (R.angleWeight_zero _ (P.end_degree_ne_two hE s 1))
  rw [hg,hr]
  ring

theorem regular_A_lower (t : T) :
    (∑ j : Fin 3, (highAngle (R := R) (P.endSector (t,j) 0) +
        highAngle (R := R) (P.endSector (t,j) 1))) ≤ R.faceA (P.1 t) := by
  unfold faceA
  letI : NeZero (R.len (P.1 t)) := ⟨(R.positive _).ne'⟩
  change _ ≤ ∑ k : ZMod (R.len (P.1 t)), highAngle (R := R) ⟨P.1 t,k⟩
  rw [P.sum_over_chart]
  have h1 (j : Fin 3) : P.endSector (t,j) 0 = P.gap (t,j) 0 := rfl
  have h2 (j : Fin 3) : P.endSector (t,j) 1 = P.run (t,j+1) 0 := P.next_gap_run _
  simp_rw [h1,h2]
  have hshift : (∑ j : Fin 3, highAngle (R := R) (P.run (t,j+1) 0)) =
      ∑ j : Fin 3, highAngle (R := R) (P.run (t,j) 0) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun j => highAngle (R := R) (P.run (t,j) 0))
  rw [Finset.sum_add_distrib,hshift]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hnon (s : R.Side) : 0 ≤ highAngle (R := R) s := by unfold highAngle; split <;> norm_num
  linarith [hnon (P.run (t,j) 1),hnon (P.gap (t,j) 1)]

noncomputable def gapResource [Fintype F] (s : Dart T) : ℚ :=
  (1/2 - R.angleWeight (P.gap s 1)) +
    (highAngle (R := R) (P.endSector s 0)+highAngle (R := R) (P.endSector s 1))/4

theorem gapResource_nonnegative [Fintype F] (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hmin : ∀ v, 2 ≤ G.degree v) (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q))
    (s : Dart T) : 0 ≤ P.gapResource s := by
  have hnon (i : Fin 2) : 0 ≤ highAngle (R := R) (P.endSector s i) := by
    unfold highAngle
    split <;> norm_num
  unfold gapResource
  by_cases hm : G.degree (P.gapMiddle s) = 2
  · by_cases he : P.Exceptional s
    · have h1 := P.exceptional_ends_high hmin hE hNoOctDec s he 0
      have h2 := P.exceptional_ends_high hmin hE hNoOctDec s he 1
      change 4 ≤ G.degree (R.vertex (P.endSector s 0).1 (P.endSector s 0).2) at h1
      change 4 ≤ G.degree (R.vertex (P.endSector s 1).1 (P.endSector s 1).2) at h2
      rw [P.angle_at_gap hS hL hE,if_pos hm,if_pos he]
      norm_num [highAngle,h1,h2]
    · rw [P.angle_at_gap hS hL hE,if_pos hm,if_neg he]
      linarith [hnon 0,hnon 1]
  · rw [R.angleWeight_zero _ hm]
    linarith [hnon 0,hnon 1]

theorem resource_pays_modes1and3 [Fintype F]
    (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hmin : ∀ v, 2 ≤ G.degree v) (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q))
    (s : Dart T) :
    (if P.Mode1 s ∨ P.Mode3 s then (3/2 : ℚ) else 0) ≤ 6*P.gapResource s := by
  classical
  split
  · rename_i hm
    have hnon (i : Fin 2) : 0 ≤ highAngle (R := R) (P.endSector s i) := by
      unfold highAngle
      split <;> norm_num
    rcases hm with hm | hm
    · unfold gapResource
      rw [R.angleWeight_zero _ hm.2]
      linarith [hnon 0,hnon 1]
    · obtain ⟨i,hi⟩ := hm.2.2.2
      have hn : ¬ P.Exceptional s := by
        intro h
        have hDec : R.len (P.gapOpposite s) = 10 := h.2
        have := hm.2.2.1
        omega
      unfold gapResource
      rw [P.angle_at_gap hS hL hE,if_pos hm.2.1,if_neg hn]
      change 4 ≤ G.degree (R.vertex (P.endSector s i).1 (P.endSector s i).2) at hi
      fin_cases i
      · have hi' : highAngle (R := R) (P.endSector s 0) = 1 := if_pos hi
        rw [hi']
        linarith [hnon 1]
      · have hi' : highAngle (R := R) (P.endSector s 1) = 1 := if_pos hi
        rw [hi']
        linarith [hnon 0]
  · linarith [P.gapResource_nonnegative hS hL hmin hE hNoOctDec s]

theorem full_regular_payment [Fintype F] (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hu : ∀ t, R.octSides (P.1 t) = 6)
    (hmin : ∀ v, 2 ≤ G.degree v) (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q)) (t : T) :
    (∑ j : Fin 3, if P.Mode1 (t,j) ∨ P.Mode3 (t,j) then (3/2 : ℚ) else 0) ≤
      6 * faceSlack (R.faceU (P.1 t)) (R.faceA (P.1 t)) (R.faceQ (P.1 t)) := by
  classical
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ =>
    P.resource_pays_modes1and3 hS hL hmin hE hNoOctDec (t,j))
  rw [←Finset.mul_sum] at hp
  apply hp.trans
  have hu' := R.faceU_regular hS (P.1 t) (P.2 t).length (hu t)
  have hA := P.regular_A_lower t
  have hQ := P.regular_Q_eq hE t
  have hRun : (∑ j : Fin 3, R.angleWeight (P.run (t,j) 1)) ≤ 3 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun j _ => R.angleWeight_le_one (P.run (t,j) 1) (P.2 t).length.ge)
    simpa using h
  unfold gapResource
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div] at hQ hA ⊢
  norm_num at ⊢
  unfold faceSlack
  linarith

#print axioms full_regular_payment
end ChartSystem
end Ribbon
end OSP.Thrackle
