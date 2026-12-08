import FranklHelper
import FranklRegular

open Finset Function
open scoped BigOperators
namespace OSP.Frankl
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def labelAbsence (F : Finset (Finset α)) : Option α→ℚ
  | none => 1
  | some x => ((F.filter fun A => x∉A).card:ℚ)/F.card

def bitType {j : ℕ} : Helper.Bit α j → Option α
  | none => none
  | some (_,x) => some x

def indexedScheme {J I : Type} [Fintype J] [DecidableEq J] (L : J→ℕ) (kind : I→J) :
    ReadScheme (Pool L) I where
  mask p i := (makeScheme L).mask p (kind i)
  main_not_mask p i := (makeScheme L).main_not_mask p (kind i)

def helperScheme (L : Option α→ℕ) (j : ℕ) :
    ReadScheme (Pool L) (Helper.Bit α j) := indexedScheme L bitType

def helperPoolLaw (F : Finset (Finset α)) (j : ℕ) (L : Option α→ℕ)
    (c : ℚ) (d : Option α→ℚ) (p : Pool L) : Helper.Alphabet F j→ℚ :=
  Helper.law (maskValue c d p.1)

def commonAbsence (C c : ℚ) (d : Option α→ℚ) : ℚ := C*(c*∏ i,d i)

theorem label_absence_of_low (F : Finset (Finset α)) (hF : F.Nonempty) {τ : ℚ}
    (hτ : 0<τ) (hlow : ∀ x, (countContaining F x:ℚ)/F.card<τ) (i : Option α) :
    1-τ<labelAbsence F i := by
  cases i with
  | none => change 1-τ<1; linarith
  | some x =>
    change 1-τ<((F.filter fun A => x∉A).card:ℚ)/F.card
    have hh := congrArg (fun n : ℕ => (n:ℚ))
      (card_filter_add_card_filter_not (s:=F) (fun A => x∈A))
    push_cast at hh
    have hFpos : (0:ℚ)<F.card := by exact_mod_cast card_pos.mpr hF
    have hL := (div_lt_iff₀ hFpos).mp (hlow x)
    unfold countContaining at hL
    apply (lt_div_iff₀ hFpos).mpr
    linarith

structure HelperCalibration (F : Finset (Finset α)) (τ : ℚ) (t : ℕ) where
  C : ℚ
  c : ℚ
  L : Option α→ℕ
  d : Option α→ℚ
  j : ℕ
  jpos : 0<j
  cpos : 0<c
  cunit : c<1
  dpos : ∀ i, 0<d i
  dunit : ∀ i, d i<1
  Llarge : ∀ i, t≤L i
  balance : ∀ i, labelAbsence F i * c^(L i)*d i=C
  Cunit : C<1
  good : 1-τ<commonAbsence C c d
  monotone : ∀ r : Option (Option α), maskValue c d r/Helper.N F j ≤ 1-maskValue c d r

theorem helper_calibration (F : Finset (Finset α)) (hF : 1<F.card)
    (τ : ℚ) (hτ : 0<τ) (hτ' : τ<1)
    (hlow : ∀ x, (countContaining F x:ℚ)/F.card<τ) (t : ℕ) :
    Nonempty (HelperCalibration F τ t) := by
  classical
  have hFn : F.Nonempty := card_pos.mp (by omega)
  let zs := (univ : Finset (Option α)).image (labelAbsence F)
  have hzs : zs.Nonempty := ⟨1,mem_image.mpr ⟨none,mem_univ _,rfl⟩⟩
  let zmin := zs.min' hzs
  have hlow' : 1-τ<zmin := by
    obtain ⟨i,_,he⟩ := mem_image.mp (min'_mem zs hzs)
    change 1-τ<zs.min' hzs
    rw [← he]
    exact label_absence_of_low F hFn hτ hlow i
  obtain ⟨C,hC₁,hC₂⟩ := exists_between hlow'
  have hZ (i : Option α) : C<labelAbsence F i :=
    hC₂.trans_le (min'_le zs _ (mem_image_of_mem _ (mem_univ i)))
  have hCu : C<1 := hZ none
  obtain ⟨c,L,d,hc,hcu,hb,hgoal⟩ := calibrate_finitely_many
    (labelAbsence F) (show 0<1-τ by linarith) hC₁ hZ t
  have hv (r : Option (Option α)) : maskValue c d r<1 := by
    cases r with
    | none => exact hcu
    | some i => exact (hb i).2.2.1
  obtain ⟨j,hj,hm⟩ := Helper.common_helper_size hF (maskValue c d) hv
  exact ⟨⟨C,c,L,d,j,hj,hc,hcu,fun i => hc.trans_le (hb i).2.1,
    fun i => (hb i).2.2.1,fun i => (hb i).1,fun i => (hb i).2.2.2,
    hCu,hgoal,hm⟩⟩

namespace HelperCalibration
variable {F : Finset (Finset α)} {τ : ℚ} {t : ℕ} (H : HelperCalibration F τ t)

abbrev S := helperScheme H.L H.j
abbrev q := helperPoolLaw F H.j H.L H.c H.d
abbrev θ := commonAbsence H.C H.c H.d

theorem labelValue_pos (r : Option (Option α)) : 0<maskValue H.c H.d r := by
  cases r with
  | none => exact H.cpos
  | some i => exact H.dpos i

theorem labelValue_unit (r : Option (Option α)) : maskValue H.c H.d r<1 := by
  cases r with
  | none => exact H.cunit
  | some i => exact H.dunit i

theorem theta_unit (hτ : τ<1) : H.θ<1 := by
  have hCpos : 0<H.C := by
    have h := H.balance none
    change 1 * H.c^(H.L none)*H.d none=H.C at h
    rw [← h]
    exact mul_pos (mul_pos (by norm_num) (pow_pos H.cpos _)) (H.dpos none)
  have hd : (∏ i,H.d i)≤1 := Finset.prod_le_one (fun i _ => (H.dpos i).le)
    (fun i _ => (H.dunit i).le)
  have hB : H.c * (∏ i,H.d i)≤1 := (mul_le_mul_of_nonneg_left hd H.cpos.le).trans (by linarith [H.cunit])
  exact (mul_le_mul_of_nonneg_left hB hCpos.le).trans_lt (by simpa using H.Cunit)

theorem q_pos (hF : F.Nonempty) (p : Pool H.L) (b : Helper.Alphabet F H.j) : 0<H.q p b :=
  Helper.law_pos hF (H.labelValue_pos p.1) (H.labelValue_unit p.1) b

theorem q_sum (hF : F.Nonempty) (p : Pool H.L) : (∑ b,H.q p b)=1 :=
  Helper.law_sum hF _

theorem q_monotone (hF : Helper.Closed F) (p : Pool H.L) (a b : Helper.Alphabet F H.j) :
    H.q p a ≤ H.q p (Helper.join hF a b) :=
  Helper.law_left_monotone hF (H.monotone p.1) a b

theorem data_prob (hF : F.Nonempty) (p : Pool H.L) (i : Helper.Bit α H.j) :
    ReadScheme.probAbsent (H.q p) (fun b => Helper.data b i) =
      maskValue H.c H.d p.1 * labelAbsence F (bitType i) := by
  rw [ReadScheme.probAbsent_eq_indicator]
  cases i with
  | none => exact Helper.law_data_absent hF _ none
  | some i =>
    rcases i with ⟨j,x⟩
    exact Helper.law_data_absent hF _ (some (j,x))

theorem mark_prob (hF : F.Nonempty) (p : Pool H.L) :
    ReadScheme.probAbsent (H.q p) Helper.mark = maskValue H.c H.d p.1 := by
  rw [ReadScheme.probAbsent_eq_indicator]
  exact Helper.law_marker_absent hF _

theorem calibrated_orbit (hF : F.Nonempty) (p : Pool H.L) (i : Helper.Bit α H.j) :
    ReadScheme.probAbsent (H.q p) (fun b => Helper.data b i) *
      (∏ r : {r // r∈H.S.mask p i}, ReadScheme.probAbsent (H.q r.val) Helper.mark) = H.θ := by
  rw [H.data_prob hF]
  simp only [H.mark_prob hF]
  have hProd : (∏ r : ↥(H.S.mask p i), maskValue H.c H.d r.val.1) =
      ∏ r ∈ (makeScheme H.L).mask p (bitType i), maskValue H.c H.d r.1 :=
    Finset.prod_coe_sort (H.S.mask p i) (fun r : Pool H.L => maskValue H.c H.d r.1)
  rw [hProd]
  calc
    maskValue H.c H.d p.1 * labelAbsence F (bitType i) *
        (∏ r ∈ (makeScheme H.L).mask p (bitType i), maskValue H.c H.d r.1) =
        labelAbsence F (bitType i) * (maskValue H.c H.d p.1 *
          (∏ r ∈ (makeScheme H.L).mask p (bitType i), maskValue H.c H.d r.1)) := by ring
    _ = _ := ?_
  rw [mask_product]
  change _ = H.C*(H.c*∏ i,H.d i)
  have he := H.balance (bitType i)
  calc
    _ = (labelAbsence F (bitType i)*H.c^(H.L (bitType i))*H.d (bitType i))*(H.c*∏ i,H.d i) := by ring
    _ = _ := by rw [he]

theorem mask_large (p : Pool H.L) (i : Helper.Bit α H.j) : t≤(H.S.mask p i).card :=
  (H.Llarge (bitType i)).trans ((scheme_common_count H.L p (bitType i)).trans
    (card_filter_le _ _))

abbrev generator {k : ℕ} (m : Pool H.L→Helper.Alphabet F H.j→ℕ) :=
  H.S.edge Helper.data Helper.mark (k:=k) m

theorem chosen_generator_structure (hF : F.Nonempty) (hτ : τ<1) {k : ℕ} (hk : 0<k) (ht : 0<t)
    (m : Pool H.L→Helper.Alphabet F H.j→ℕ)
    (hm : ∀ p, ∑ b,m p b=k) (hmq : ∀ p b, (m p b:ℚ)=k*H.q p b)
    (htop : ∀ p, t≤m p none) :
    Injective (H.generator (k:=k) m) ∧
    Bipartite.Common t (incidence (H.generator (k:=k) m)) ∧
    Bipartite.ShoreTransitive (incidence (H.generator (k:=k) m)) ∧
    ∃ a b : ℕ, 0<a ∧ 0<b ∧
      (∀ w, (Bipartite.leftNeighbors (incidence (H.generator (k:=k) m)) w).card=a) ∧
      (∀ x, (Bipartite.rightNeighbors (incidence (H.generator (k:=k) m)) x).card=b) := by
  classical
  let p : Pool H.L := ⟨none,⟨0,by simp [poolCount]⟩⟩
  let i : Helper.Bit α H.j := none
  obtain ⟨A,hA⟩ := hF
  let bfree : Helper.Alphabet F H.j := some (fun _ => ⟨A,hA⟩)
  have hfree (w : ReadScheme.OutTape (k:=k) m) (p : Pool H.L) :
      ∃ r, ¬Helper.mark (w.val p r) := by
    have hpos : (0:ℚ)< (m p bfree : ℚ) := by
      rw [hmq]
      exact mul_pos (by exact_mod_cast hk) (H.q_pos ⟨A,hA⟩ p bfree)
    obtain ⟨r,hr⟩ := ReadScheme.exact_has_state m w p bfree (by exact_mod_cast hpos)
    exact ⟨r,by rw [hr]; simp [bfree,Helper.mark]⟩
  have hinj := H.S.edge_injective Helper.data Helper.mark m (fun _ _ => Helper.data_injective) hfree
  exact ⟨hinj,H.S.incidence_common Helper.data Helper.mark m hk ht none rfl Helper.marked_top hm htop p i
      (H.mask_large p i),H.S.edge_transitive Helper.data Helper.mark m,
    H.S.incidence_degrees_positive Helper.data Helper.mark H.q m hm hmq H.θ
      (H.calibrated_orbit ⟨A,hA⟩) (H.theta_unit hτ) hk p i hinj⟩

end HelperCalibration

#print axioms helper_calibration
#print axioms HelperCalibration.calibrated_orbit
#print axioms HelperCalibration.chosen_generator_structure
end
end OSP.Frankl
