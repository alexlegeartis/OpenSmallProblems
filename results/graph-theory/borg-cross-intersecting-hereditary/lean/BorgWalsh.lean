import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace OSP.Borg
open Finset
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Hereditary (H : Finset (Finset ι)) : Prop :=
  ∀ ⦃X Y⦄, X ∈ H → Y ⊆ X → Y ∈ H

def Cross (A B : Finset (Finset ι)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ B, (X ∩ Y).Nonempty

def star (H : Finset (Finset ι)) (i : ι) : Finset (Finset ι) :=
  H.filter (fun X => i ∈ X)

def bestStar (H : Finset (Finset ι)) : ℕ :=
  Finset.univ.sup (fun i : ι => (star H i).card)

theorem star_maximal (H : Finset (Finset ι)) (i : ι) : (star H i).card ≤ bestStar H :=
  Finset.le_sup (f := fun i => (star H i).card) (Finset.mem_univ i)

theorem star_half (H : Finset (Finset ι)) (hH : Hereditary H) :
    2*bestStar H ≤ H.card := by
  suffices h : ∀ i : ι, 2*(star H i).card ≤ H.card by
    by_cases hN : H.card=0
    · have he : H=∅ := Finset.card_eq_zero.mp hN
      simp [he,bestStar,star]
    · have hh : bestStar H ≤ H.card/2 := by
        apply Finset.sup_le
        intro i _
        have := h i
        omega
      omega
  intro i
  let F := star H i
  let G := H.filter (fun X => i ∉ X)
  have hmaps : Set.MapsTo (fun X : Finset ι => X.erase i) ↑F ↑G := by
    intro X hX
    have h₁ := (Finset.mem_filter.mp hX).1
    exact Finset.mem_filter.mpr ⟨hH h₁ (Finset.erase_subset _ _),Finset.notMem_erase _ _⟩
  have hinj : Set.InjOn (fun X : Finset ι => X.erase i) ↑F := by
    intro X hX Y hY h
    have hx := (Finset.mem_filter.mp hX).2
    have hy := (Finset.mem_filter.mp hY).2
    calc
      X = insert i (X.erase i) := (Finset.insert_erase hx).symm
      _ = insert i (Y.erase i) := congrArg (insert i) h
      _ = Y := Finset.insert_erase hy
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  have he : F.card + G.card = H.card := by
    exact Finset.card_filter_add_card_filter_not (s := H) (fun X => i ∈ X)
  change 2*F.card ≤ H.card
  omega

theorem bestStar_positive (H : Finset (Finset ι)) (hN : ∃ X ∈ H, X.Nonempty) :
    0 < bestStar H := by
  obtain ⟨X,hX,i,hi⟩ := hN
  have h₁ : 0 < (star H i).card := Finset.card_pos.mpr ⟨X,Finset.mem_filter.mpr ⟨hX,hi⟩⟩
  exact h₁.trans_le (star_maximal H i)

theorem cross_star (H : Finset (Finset ι)) (i : ι) : Cross (star H i) (star H i) := by
  intro X hX Y hY
  exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hX).2,(Finset.mem_filter.mp hY).2⟩⟩

end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators symmDiff
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def chi (A B : Finset ι) : ℝ :=
  ∏ i : ι, if i ∈ A ∧ i ∈ B then -1 else 1

theorem chi_comm (A B : Finset ι) : chi A B = chi B A := by simp only [chi,and_comm]

theorem chi_mul (A B C : Finset ι) : chi A B * chi A C = chi A (B ∆ C) := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  classical
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
    simp [Finset.mem_symmDiff, hA,hB,hC]

@[simp] theorem chi_empty (A : Finset ι) : chi A ∅ = 1 := by simp [chi]

theorem chi_singleton {A : Finset ι} {i : ι} (hi : i ∈ A) : chi A {i} = -1 := by
  unfold chi
  rw [Finset.prod_eq_single i]
  · simp [hi]
  · intro j hj hne
    simp [hne]
  · simp

theorem chi_disjoint {A B : Finset ι} (h : Disjoint A B) : chi A B = 1 := by
  unfold chi
  apply Finset.prod_eq_one
  intro i hi
  have he : ¬ (i ∈ A ∧ i ∈ B) := fun hh => (Finset.disjoint_left.mp h) hh.1 hh.2
  simp [he]

theorem chi_subcube_sum (A D : Finset ι) :
    (∑ X ∈ A.powerset, chi X D) = if Disjoint A D then (A.powerset.card:ℝ) else 0 := by
  classical
  by_cases h : Disjoint A D
  · rw [if_pos h]
    have hh (X : Finset ι) (hX : X ∈ A.powerset) : chi X D = 1 :=
      chi_disjoint (h.mono_left (Finset.mem_powerset.mp hX))
    rw [Finset.sum_congr rfl hh]; simp
  · rw [if_neg h]
    have hN : (A ∩ D).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro he; exact h (Finset.disjoint_iff_inter_eq_empty.mpr he))
    obtain ⟨i,hi⟩ := hN
    obtain ⟨hiA,hiD⟩ := Finset.mem_inter.mp hi
    let e : Finset ι ≃ Finset ι :=
      { toFun := fun X => X ∆ {i}
        invFun := fun X => X ∆ {i}
        left_inv := fun X => symmDiff_symmDiff_cancel_right _ _
        right_inv := fun X => symmDiff_symmDiff_cancel_right _ _ }
    have hMem (X : Finset ι) : X ∈ A.powerset ↔ e X ∈ A.powerset := by
      have hh (Y : Finset ι) (hY : Y ⊆ A) : e Y ⊆ A := by
        intro j hj
        change j ∈ Y ∆ {i} at hj
        rcases Finset.mem_symmDiff.mp hj with hh|hh
        · exact hY hh.1
        · have he := Finset.mem_singleton.mp hh.1
          subst j
          exact hiA
      simp only [Finset.mem_powerset]
      constructor
      · exact hh X
      · intro hX
        have ht := hh (e X) hX
        have he : e (e X)=X := e.left_inv X
        rwa [he] at ht
    have hsum : (∑ X ∈ A.powerset, chi X D) = ∑ X ∈ A.powerset, -chi X D := by
      apply Finset.sum_equiv e hMem
      intro X hX
      change chi X D = -chi (X ∆ {i}) D
      rw [chi_comm (X ∆ {i}) D,← chi_mul, chi_singleton hiD, chi_comm D X]
      ring
    rw [Finset.sum_neg_distrib] at hsum
    linarith
#print axioms chi_subcube_sum
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators symmDiff
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def overlap (H : Finset (Finset ι)) (D : Finset ι) : Finset (Finset ι) :=
  H.filter (fun X => X ∆ D ∈ H)

theorem overlap_bound (H : Finset (Finset ι)) (D : Finset ι) (hD : D.Nonempty) :
    (overlap H D).card ≤ 2*bestStar H := by
  obtain ⟨i,hi⟩ := hD
  let V := overlap H D
  let A := V.filter (fun X => i ∈ X)
  let B := V.filter (fun X => i ∉ X)
  have hA : A ⊆ star H i :=
    fun X hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩
  let f := fun X : Finset ι => X ∆ D
  have hf (X : Finset ι) : f (f X) = X := symmDiff_symmDiff_cancel_right _ _
  have hMap : Set.MapsTo f ↑B ↑A := by
    intro X hx
    obtain ⟨h,hiX⟩ := Finset.mem_filter.mp hx
    obtain ⟨hX,hXD⟩ := Finset.mem_filter.mp h
    have hAf : f X ∈ V := Finset.mem_filter.mpr ⟨hXD, by change f (f X) ∈ H; rwa [hf]⟩
    exact Finset.mem_filter.mpr ⟨hAf,Finset.mem_symmDiff.mpr (Or.inr ⟨hi,hiX⟩)⟩
  have hiB : Set.InjOn f ↑B := by
    intro X hX Y hY he
    exact (hf X).symm.trans ((congrArg f he).trans (hf Y))
  have h₁ := (Finset.card_le_card hA).trans (star_maximal H i)
  have h₂ := Finset.card_le_card_of_injOn f hMap hiB
  have hs : A.card+B.card=V.card := Finset.card_filter_add_card_filter_not (s := V) (fun X => i ∈ X)
  change V.card ≤ _
  omega

theorem cube_eq_powerset : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
  ext X
  simp

theorem chi_cube_sum (D : Finset ι) :
    (∑ X : Finset ι, chi X D) = if D=∅ then (Fintype.card (Finset ι):ℝ) else 0 := by
  rw [cube_eq_powerset,chi_subcube_sum]
  simp [Finset.disjoint_left,Finset.eq_empty_iff_forall_notMem,cube_eq_powerset.symm]

def cubeSize (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ := Fintype.card (Finset ι)

theorem cubeSize_pos : 0 < cubeSize ι := by
  unfold cubeSize
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Finset ι))

def coeff (U : Finset (Finset ι)) (D : Finset ι) : ℝ :=
  (∑ T ∈ U, chi T D)/cubeSize ι

theorem coeff_empty (U : Finset (Finset ι)) : coeff U ∅ = (U.card:ℝ)/cubeSize ι := by simp [coeff]

theorem parseval (U : Finset (Finset ι)) :
    (∑ D : Finset ι, (coeff U D)^2) = (U.card:ℝ)/cubeSize ι := by
  classical
  let c := cubeSize ι
  have hc : 0<c := cubeSize_pos
  have hh (D : Finset ι) : (coeff U D)^2 = (∑ T ∈ U, ∑ S ∈ U, chi T D*chi S D)/c^2 := by
    rw [coeff,div_pow,pow_two (∑ T ∈ U, chi T D), Finset.sum_mul]
    simp only [Finset.mul_sum,c]
  simp only [hh,← Finset.sum_div]
  have he : (∑ D : Finset ι, ∑ T ∈ U, ∑ S ∈ U, chi T D*chi S D) =
      ∑ T ∈ U, ∑ S ∈ U, ∑ D : Finset ι, chi T D*chi S D := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun T _ => Finset.sum_comm)
  rw [he]
  have hInner (T S : Finset ι) :
      (∑ D : Finset ι, chi T D*chi S D) = if T=S then c else 0 := by
    simpa only [chi_comm T,chi_comm S,chi_mul,symmDiff_eq_empty,c,cubeSize] using chi_cube_sum (T ∆ S)
  simp only [hInner]
  have hI (T : Finset ι) (hT : T ∈ U) : (∑ S ∈ U, if T=S then c else 0) = c := by
    simp [eq_comm,hT]
  simp [hI]
  change (U.card:ℝ)*c/c^2=(U.card:ℝ)/c
  field_simp

#print axioms overlap_bound
#print axioms parseval
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators symmDiff
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Classical

def upClosure (A : Finset (Finset ι)) : Finset (Finset ι) :=
  Finset.univ.filter (fun T => ∃ X ∈ A, X ⊆ T)

def cubeVec (signed : Bool) (A X : Finset ι) : ℝ :=
  if X ⊆ A then (if signed then chi X Finset.univ else 1) else 0

def wt (v : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ X : Finset ι, chi T X * v X

theorem wt_cubeVec_false (A T : Finset ι) :
    wt (cubeVec false A) T = if Disjoint A T then (A.powerset.card:ℝ) else 0 := by
  rw [← chi_subcube_sum]
  unfold wt cubeVec
  simp only [Bool.false_eq_true,if_false, mul_ite, mul_one,mul_zero]
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun X => X ⊆ A)) = A.powerset := by ext; simp
  rw [h]
  exact Finset.sum_congr rfl (fun X _ => chi_comm _ _)

theorem wt_cubeVec_true (A T : Finset ι) :
    wt (cubeVec true A) T = if A ⊆ T then (A.powerset.card:ℝ) else 0 := by
  have h : Disjoint A (T ∆ Finset.univ) ↔ A ⊆ T := by
    simp only [Finset.disjoint_left,Finset.mem_symmDiff,Finset.mem_univ,not_true,and_false,
      true_and,false_or,not_not]
    rfl
  have hr := chi_subcube_sum A (T ∆ Finset.univ)
  simp only [h] at hr
  rw [← hr]
  unfold wt cubeVec
  simp only [if_true,mul_ite,mul_zero,chi_comm T,chi_mul]
  rw [← Finset.sum_filter]
  have hh : (Finset.univ.filter (fun X => X ⊆ A)) = A.powerset := by ext; simp
  rw [hh]

theorem wt_inverse (v : Finset ι → ℝ) (X : Finset ι) :
    (∑ T : Finset ι, chi T X * wt v T)/cubeSize ι = v X := by
  unfold wt
  simp only [Finset.mul_sum,← mul_assoc,chi_mul]
  rw [Finset.sum_comm]
  have h (Y : Finset ι) :
      (∑ x : Finset ι, chi x (X ∆ Y) * v Y) = if X=Y then cubeSize ι*v Y else 0 := by
    rw [← Finset.sum_mul,chi_cube_sum]
    by_cases h : X=Y <;> simp [h,cubeSize]
  simp only [h]
  simp [eq_comm]
  exact (mul_div_cancel_left₀ _ (cubeSize_pos (ι := ι)).ne').symm

theorem partial_fourier (H U : Finset (Finset ι)) (v : Finset ι → ℝ)
    (hv : ∀ Y ∉ H, v Y=0) (X : Finset ι) :
    (∑ Y ∈ H, coeff U (X ∆ Y)*v Y) = (∑ T ∈ U, chi T X*wt v T)/cubeSize ι := by
  simp only [coeff,← mul_div_right_comm,Finset.sum_mul,← Finset.sum_div,← chi_mul,mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  unfold wt
  rw [Finset.mul_sum]
  exact Finset.sum_subset (subset_univ _) (fun Y _ hy => by rw [hv Y hy,mul_zero,mul_zero])

theorem vec_eigens_one (H A : Finset (Finset ι)) (hH : Hereditary H) (hA : A ⊆ H)
    (Z : Finset ι) (hZ : Z ∈ A) (X : Finset ι) :
    (∑ Y ∈ H, coeff (upClosure A) (X ∆ Y)*cubeVec true Z Y) = cubeVec true Z X := by
  rw [partial_fourier H (upClosure A) (cubeVec true Z) (fun Y hy => if_neg (fun hs => hy (hH (hA hZ) hs)))]
  rw [← wt_inverse (cubeVec true Z) X]
  congr 1
  apply Finset.sum_subset (subset_univ _)
  intro T ht hn
  rw [wt_cubeVec_true,if_neg,mul_zero]
  exact fun hh => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ T,Z,hZ,hh⟩)

theorem vec_eigens_zero (H A B : Finset (Finset ι)) (hH : Hereditary H) (hB : B ⊆ H) (hab : Cross A B)
    (Z : Finset ι) (hZ : Z ∈ B) (X : Finset ι) :
    (∑ Y ∈ H, coeff (upClosure A) (X ∆ Y)*cubeVec false Z Y) = 0 := by
  rw [partial_fourier H (upClosure A) (cubeVec false Z) (fun Y hy => if_neg (fun hs => hy (hH (hB hZ) hs)))]
  have h : ∀ T ∈ upClosure A, wt (cubeVec false Z) T=0 := by
    intro T ht
    obtain ⟨W,hw,hs⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨i,hi⟩ := hab W hw Z hZ
    have hi' := Finset.mem_inter.mp hi
    exact (wt_cubeVec_false Z T).trans (if_neg (fun hh => (Finset.disjoint_left.mp hh) hi'.2 (hs hi'.1)))
  rw [Finset.sum_eq_zero (fun T ht => by rw [h T ht,mul_zero]),zero_div]

#print axioms vec_eigens_one
#print axioms vec_eigens_zero
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators symmDiff
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Classical

def centered (U : Finset (Finset ι)) (D : Finset ι) : ℝ :=
  if D=∅ then 0 else coeff U D

theorem centered_parseval (U : Finset (Finset ι)) :
    (∑ D : Finset ι, (centered U D)^2) =
      ((U.card:ℝ)/cubeSize ι)*(1-(U.card:ℝ)/cubeSize ι) := by
  classical
  have h := parseval U
  have he : (∑ D : Finset ι, ((centered U D)^2+(if D=∅ then (coeff U ∅)^2 else 0))) =
      ∑ D : Finset ι, (coeff U D)^2 := by
    apply Finset.sum_congr rfl
    intro D hD
    by_cases hD : D=∅ <;> simp [centered,hD]
  rw [Finset.sum_add_distrib] at he
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  rw [h,coeff_empty] at he
  linarith only [he,show ((U.card:ℝ)/cubeSize ι)*(1-(U.card:ℝ)/cubeSize ι)=
    (U.card:ℝ)/cubeSize ι-((U.card:ℝ)/cubeSize ι)^2 by ring]

theorem centered_square_sum (H U : Finset (Finset ι)) :
    (∑ X ∈ H, ∑ Y ∈ H, (centered U (X∆Y))^2) ≤
      (2*bestStar H:ℝ)*(((U.card:ℝ)/cubeSize ι)*(1-(U.card:ℝ)/cubeSize ι)) := by
  classical
  let f := fun D => (centered U D)^2
  have reindex (X : Finset ι) : (∑ Y ∈ H, f (X ∆ Y)) =
      ∑ D : Finset ι, if X ∆ D ∈ H then f D else 0 := by
    let e : Finset ι ≃ Finset ι :=
      { toFun := fun Y => X ∆ Y,
        invFun := fun Y => X ∆ Y,
        left_inv := fun Y => symmDiff_symmDiff_cancel_left _ _,
        right_inv := fun Y => symmDiff_symmDiff_cancel_left _ _ }
    rw [← Finset.sum_filter]
    apply Finset.sum_equiv e
    · intro Y
      simp [e,symmDiff_symmDiff_cancel_left]
    · intro Y hY
      rfl
  change (∑ X ∈ H, ∑ Y ∈ H, f (X∆Y)) ≤ _
  simp only [reindex]
  rw [Finset.sum_comm,← centered_parseval,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  by_cases hD : D=∅
  · simp [f,centered,hD]
  · have hd := overlap_bound H D (Finset.nonempty_iff_ne_empty.mpr hD)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)

theorem chi_ne_zero (X A : Finset ι) : chi X A ≠ 0 := by
  unfold chi
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split <;> norm_num

theorem cubeVec_independent (H A : Finset (Finset ι)) (hA : A ⊆ H) (sig : Bool) :
    LinearIndependent ℝ (fun Z : ↥A => fun X : ↥H => cubeVec sig Z.1 X.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  let S := Finset.univ.filter (fun j : ↥A => g j ≠ 0)
  have hNE : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨Z,hZ,hmax⟩ := Finset.exists_max_image S (fun W : ↥A => W.1.card) hNE
  let X : ↥H := ⟨Z.1,hA Z.2⟩
  have hval := congrFun hg X
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hval
  rw [Finset.sum_eq_single Z] at hval
  · have hv : cubeVec sig Z.1 X.1 ≠ 0 := by
      simp only [X,cubeVec,Finset.Subset.refl,if_true]
      split
      · exact chi_ne_zero _ _
      · norm_num
    exact (mul_ne_zero (Finset.mem_filter.mp hZ).2 hv) hval
  · intro W hW hn
    by_cases hgW : g W = 0
    · simp [hgW]
    have hm : W.1.card ≤ Z.1.card :=
      hmax W (Finset.mem_filter.mpr ⟨hW,hgW⟩)
    have hsub : ¬ Z.1 ⊆ W.1 := fun hs => hn (Subtype.ext ((Finset.eq_of_subset_of_card_le hs hm).symm))
    simp [cubeVec,X,hsub]
  · simp

#print axioms centered_square_sum
#print axioms cubeVec_independent
end
end OSP.Borg
