import BorsukSevenSmallWeightGap
import BorsukSevenWideCentered

open scoped BigOperators
namespace OSP.Borsuk
open BorsukSevenWidthSimplex (centeredEnergy)

open ThickCertificate
theorem all_small_weight_condition : smallWeightBoxes.all (fun box=>decide (box.ell<2*box.ql))=true := by decide +kernel

theorem seven_small_weight_chart {box : SmallWeightBox} (hbox : box∈smallWeightBoxes) {r S u k : ℝ} {p : Fin 8 → Fin 7 → ℝ}
    {w b : Fin 8 → ℝ} {x : Fin 7 → ℝ} {i : Fin 8} {d e : Fin 7 → ℝ}
    (hw : ∀ j, 0 < w j) (hW : ∑ j, w j = 1)
    (hcent : ∀ k, (∑ j, w j * p j k) = 0)
    (hp : ∀ j, energy (p j) = r^2) (hDist : ∀ j k, sqDistance (p j) (p k) ≤ 1)
    (hmin : ∀ j, w i ≤ w j) (hmax : ∀ j, w j ≤ w 0)
    (hql : (box.ql:ℝ)≤w i) (hqh : w i≤box.qh) (hpH : w 0≤box.ph)
    (hhi : 1-2*r^2≤box.ell)
    (hx : x = fun k => ∑ j, b j * p j k)
    (hS : 0 < S) (hu₀ : 0 ≤ u) (hu₁ : u ≤ box.u)
    (hk0 : 0≤k) (hk1 : k≤box.ub)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, 0 ≤ e j)
    (hdS : ∑ j,d j ≤ k*(1-2*r^2-w 0)/(w i))
    (heS : ∑ j,e j ≤ (1-w 0)/(w i)*u+k*(1-2*r^2-w 0)/(w i))
    (hb0 : coordinatesDot x (p 0) = 0)
    (hb : ∀ j : Fin 7, coordinatesDot x (p j.succ) = S * (-u - d j + e j)) :
    energy x < S^2 := by
  let l := 1-2*r^2
  let q := w i
  let q₂ := max q (1-q-6*w 0)
  let D (j k : Fin 8) := if j=k then 0 else 1-sqDistance (p j) (p k)
  have hD (j k : Fin 8) : 0 ≤ D j k := by
    by_cases h : j=k
    · simp [D,h]
    · simpa [D,h] using sub_nonneg.mpr (hDist j k)
  have hdiag (j : Fin 8) : D j j = 0 := by simp [D]
  have hsym (j k : Fin 8) : D j k = D k j := by
    have h : sqDistance (p j) (p k)=sqDistance (p k) (p j) := by
      unfold sqDistance
      exact Finset.sum_congr rfl fun _ _=>by ring
    by_cases hh:j=k
    · subst k; rfl
    · simp [D,hh,Ne.symm hh,h]
  have hrows : ∀ j,w j+(∑ k,D j k*w k)=l := eight_contact_weight_rows hW hcent hp
  have ht := List.all_eq_true.mp all_small_weight_condition box hbox
  have htR : (box.ell:ℝ)<2*box.ql := by exact_mod_cast of_decide_eq_true ht
  have hbounded : 1-2*r^2<2*w i := lt_of_le_of_lt hhi (htR.trans_le (by linarith only [hql]))
  have hwL (j : Fin 8) : w j ≤ l := le_of_add_le_of_nonneg_left (hrows j).le
    (Finset.sum_nonneg fun k _=>mul_nonneg (hD j k) (hw k).le)
  have hqUpper : q≤1/8 := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hmin j)
    have hh : 8*q ≤ 1 := by simpa [q,hW,nsmul_eq_mul] using h
    linarith
  have hpLower : 1/8≤w 0 := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hmax j)
    have hh : 1≤8*w 0 := by simpa [hW,nsmul_eq_mul] using h
    linarith
  have hpq : (1-q)/7≤w 0 := by
    have h := Finset.sum_le_sum (s := Finset.univ.erase i)
      (fun j _ => hmax j)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] at h
    have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) w (Finset.mem_univ i)
    simp only [hW] at hs
    norm_num [nsmul_eq_mul] at h
    dsimp [q]
    linarith
  have hq₂L : q₂≤l := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (max_le (hmin j) (eight_second_weight (Ne.symm hj) hW hmax)).trans (hwL j)
  let U := (l/q-1)*(l/q₂-1)
  have hqP : 0<q := hw i
  have hq₂P : 0<q₂ := hqP.trans_le (le_max_left _ _)
  have hA : 0≤l/q-1 := sub_nonneg.mpr ((le_div_iff₀ hqP).2 (by simpa [q] using hwL i))
  have hB : 0≤l/q₂-1 := sub_nonneg.mpr ((le_div_iff₀ hq₂P).2 (by linarith))
  have hA1 : l/q-1<1 := by
    have hh : l/q<2 := (div_lt_iff₀ hqP).2 (by exact hbounded)
    linarith
  have hB1 : l/q₂-1≤l/q-1 := by
    exact sub_le_sub_right (div_le_div_of_nonneg_left
      (hq₂P.le.trans hq₂L) hqP (le_max_left _ _)) _
  have hU : U<1 := by
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_left hB1 hA,
      mul_pos (sub_pos.mpr hA1) (show 0<1+(l/q-1) by linarith)]
  have hPos : 0<1-Real.sqrt U := sub_pos.mpr ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2
    (by simpa using hU))
  let z : Fin 8 → ℝ := Fin.cases 0 (fun j => -u-d j+e j)
  have hz (j : Fin 8) : coordinatesDot x (p j) = S*z j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [z] using hb0
    · simpa [z] using hb k
  have hg := eight_wide_projected_width hw hW hcent hp hDist hmin hmax hbounded hx
    ((∑ j,S*z j)/8)
  change (1-Real.sqrt U)*energy x ≤ 2*energy
    (fun j => coordinatesDot x (p j)-(∑ j,S*z j)/8) at hg
  simp_rw [hz] at hg
  have hs : energy (fun j : Fin 8 => S*z j - (∑ j,S*z j)/8) = S^2*centeredEnergy z := by
    simp only [energy, centeredEnergy, Fintype.card_fin, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs] at hg
  have H := small_weight_gap hbox hql hqh hpLower hpH hpq hhi (hwL 0)
    (by
      rw [Fin.sum_univ_succ] at hW
      have hh : 0≤∑ j : Fin 7,w j.succ := Finset.sum_nonneg fun j _=>(hw j.succ).le
      linarith only [hW,hh]) (le_max_left _ _) (le_max_right _ _) hq₂L hu₀ hu₁ hk0 hk1 hd he hdS heS
  change 2*centeredEnergy z < 1-Real.sqrt U at H
  have HH := mul_lt_mul_of_pos_right H (sq_pos_of_pos hS)
  apply lt_of_mul_lt_mul_left _ hPos.le
  linarith only [HH,hg]

#print axioms seven_small_weight_chart
end OSP.Borsuk
