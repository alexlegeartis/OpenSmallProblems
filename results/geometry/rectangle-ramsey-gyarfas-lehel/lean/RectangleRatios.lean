import RectangleFractional
import Mathlib.Algebra.Order.Floor.Ring

namespace OSP.Rectangle
open Finset
set_option maxHeartbeats 1000000

def DiagonalBound (g : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F →
    (Fintype.card ι : ℝ) ≤ g * (max (alpha F) (omega F) : ℝ)^2

def ProductBound (g : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F →
    (Fintype.card ι : ℝ) ≤ g * (alpha F : ℝ) * (omega F : ℝ)

def FractionalBound (g : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Rect), Function.Injective F →
    fractional F ≤ g * (alpha F : ℝ)

theorem diagonal_to_product {g : ℝ} (hg : 0 ≤ g) (H : DiagonalBound g) : ProductBound g := by
  classical
  intro ι _ _ F _
  let a := omega F
  let b := alpha F
  let K := Σ _ : ι, Fin b
  let F' : K → Rect := fun x => F x.1
  have ha : 0 < a := omega_pos F
  have hb : 0 < b := alpha_pos F
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hFa : alpha F' ≤ b := familyMax_le _ _ (fun s h => blowup_independent F _ s h)
  have hFw : omega F' ≤ a*b := familyMax_le _ _ (fun s h => clique_copy_omega F b s h)
  obtain ⟨G,hG⟩ := disjoint_copies F' a
  obtain ⟨G',hinj,hG'⟩ := exists_distinct_realization G
  have hh := family_counts_congr G' G hG'
  have hA : alpha G' ≤ a*b := hh.1.le.trans ((separated_independent F' G hG).trans
    (Nat.mul_le_mul_left a hFa))
  have hW : omega G' ≤ a*b := hh.2.le.trans ((separated_clique F' G hG).trans hFw)
  letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  letI : Nonempty K := ⟨⟨Classical.choice ‹Nonempty ι›, ⟨0,hb⟩⟩⟩
  have h := H G' hinj
  have hmax : max (alpha G':ℝ) (omega G':ℝ) ≤ (a:ℝ)*b := by
    exact_mod_cast max_le hA hW
  have hmax0 : (0:ℝ) ≤ max (alpha G':ℝ) (omega G':ℝ) := (Nat.cast_nonneg _).trans (le_max_left ..)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax0 hmax 2) hg
  have hc : (Fintype.card (Fin a × K):ℝ) = (a:ℝ)*(Fintype.card ι:ℝ)*b := by
    simp [K,Fintype.card_sigma,mul_assoc]
  rw [hc] at h
  have hh' : (Fintype.card ι:ℝ)*((a:ℝ)*b) ≤ (g*(b:ℝ)*a)*((a:ℝ)*b) := by
    calc
      _ = (a:ℝ)*(Fintype.card ι:ℝ)*b := by ring
      _ ≤ g*((a:ℝ)*b)^2 := h.trans hs
      _ = _ := by ring
  exact le_of_mul_le_mul_right hh' (mul_pos ha' hb')

theorem product_to_diagonal {g : ℝ} (hg : 0 ≤ g) (H : ProductBound g) : DiagonalBound g := by
  intro ι _ _ F hF
  refine (H F hF).trans ?_
  have hA : (alpha F:ℝ) ≤ max (alpha F:ℝ) (omega F:ℝ) := le_max_left .. 
  have hW : (omega F:ℝ) ≤ max (alpha F:ℝ) (omega F:ℝ) := le_max_right ..
  rw [mul_assoc,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hA hW (by positivity) (by positivity)) hg

theorem fractional_to_product {g : ℝ} (H : FractionalBound g) : ProductBound g := by
  intro ι _ _ F hF
  exact (div_le_iff₀ (by exact_mod_cast omega_pos F)).mp ((uniform_fractional F).trans (H F hF))

theorem floor_mass {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (M : ℕ) :
    (M:ℝ) * (∑ i,w i) ≤ (∑ i,(⌊(M:ℝ)*w i⌋₊:ℝ)) + (Fintype.card ι:ℝ) := by
  classical
  rw [mul_sum]
  calc
    _ ≤ ∑ i, ((⌊(M:ℝ)*w i⌋₊:ℝ)+1) := sum_le_sum (fun i _ => (Nat.lt_floor_add_one _).le)
    _ = _ := by rw [sum_add_distrib]; simp

theorem product_to_fractional {g : ℝ} (hg : 0 ≤ g) (H : ProductBound g) : FractionalBound g := by
  classical
  intro ι _ _ F _
  apply fractional_le
  intro w hw
  by_contra! hbad
  let D : ℝ := (∑ i,w i) - g*(alpha F:ℝ)
  have hD : 0 < D := sub_pos.mpr hbad
  obtain ⟨M,hM⟩ := exists_nat_gt ((Fintype.card ι:ℝ)/D)
  have hbig := (div_lt_iff₀ hD).mp hM
  let m (i : ι) : ℕ := ⌊(M:ℝ)*w i⌋₊
  have hmass := floor_mass w hw.1 M
  change (M:ℝ)*(∑ i,w i) ≤ (∑ i,(m i:ℝ)) + (Fintype.card ι:ℝ) at hmass
  have hpos : 0 < (∑ i,(m i:ℝ)) := by
    have hgg : 0 ≤ (M:ℝ)*(g*(alpha F:ℝ)) := by positivity
    dsimp [D] at hbig
    nlinarith
  let K := Σ i, Fin (m i)
  have hcard : Fintype.card K = ∑ i,m i := by simp [K,Fintype.card_sigma]
  have hcardpos : 0 < Fintype.card K := by rw [hcard]; exact_mod_cast hpos
  letI : Nonempty K := Fintype.card_pos_iff.mp hcardpos
  obtain ⟨G,hinj,hG⟩ := exists_distinct_realization (fun x : K => F x.1)
  have heq := family_counts_congr G (fun x : K => F x.1) hG
  have hA : alpha G ≤ alpha F := heq.1.le.trans
    (familyMax_le _ _ (fun s h => blowup_independent F m s h))
  have hW : omega G ≤ M := by
    rw [heq.2]
    apply familyMax_le
    intro s hs
    obtain ⟨S,hS,h⟩ := blowup_clique F m s hs
    apply h.trans
    have hsc := ((feasible_iff F w).1 hw).2 S hS
    have hsum : (∑ i ∈ S,(m i:ℝ)) ≤ (M:ℝ) := by
      calc
        _ ≤ ∑ i ∈ S,(M:ℝ)*w i := sum_le_sum (fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hw.1 i)))
        _ = (M:ℝ)*(∑ i ∈ S,w i) := (mul_sum ..).symm
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg M)
    exact_mod_cast hsum
  have H' := H G hinj
  rw [hcard,Nat.cast_sum] at H'
  have hA' : (alpha G:ℝ) ≤ alpha F := by exact_mod_cast hA
  have hW' : (omega G:ℝ) ≤ M := by exact_mod_cast hW
  have ht := H'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA' hg) hW'
    (Nat.cast_nonneg _) (by positivity))
  dsimp [D] at hbig
  nlinarith

theorem three_equivalent_bounds {g : ℝ} (hg : 0 ≤ g) :
    (DiagonalBound g ↔ ProductBound g) ∧ (ProductBound g ↔ FractionalBound g) :=
  ⟨⟨diagonal_to_product hg,product_to_diagonal hg⟩,
    ⟨product_to_fractional hg,fractional_to_product⟩⟩

end OSP.Rectangle
