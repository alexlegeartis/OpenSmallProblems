import CSSCounterGeometry
namespace OSP.CSS
open scoped BigOperators
open Finset

theorem ecs_terminal_residue_check (s : Fin 30) :
    2≤s.val → 30 < ∑ i, ((((s.val:ℤ)*(ecsA i:ℤ))%30)) := by
  fin_cases s <;> decide +kernel

lemma ecs_frac_at_s (s : ℤ) (i : Fin 13) :
    Int.fract ((s:ℝ)*(ecsA i:ℝ)/30) = (((s*(ecsA i:ℤ))%30:ℤ):ℝ)/30 := by
  have E := fract_div_int_shift ((s*(ecsA i:ℤ):ℤ):ℝ) 0 30 (by decide)
  simp only [Int.floor_intCast,Int.fract_intCast,sub_zero,add_zero] at E
  push_cast at E
  simpa using E

lemma ecs_coord_sum (y : Fin 12→ℝ) (w : Fin 13→ℝ)
    (hws : (∑ i,w i)=1) (hwv : ∑ i,w i • ecsP i=y) :
    (∑ j,y j)=1-30*w 0 := by
  have H (j:Fin 12) : y j=w j.succ-w 0*(ecsA j.succ:ℝ) := by
    rw [←hwv,ecs_combination_apply]
  simp_rw [H,Finset.sum_sub_distrib,←Finset.mul_sum]
  have C : (∑ j : Fin 12,ecsA j.succ)=29 := by decide +kernel
  have C' : (∑ j : Fin 12,(ecsA j.succ:ℝ))=29 := by exact_mod_cast C
  rw [C']
  rw [Fin.sum_univ_succ] at hws
  linarith

theorem ecs_terminal_forward (y : Fin 12→ℝ) (hy : y∈ecsSimplex) (hL : y∈ecsLattice) :
    y=0 ∨ y∈Set.range ecsP := by
  obtain ⟨z,hz⟩ := hL
  obtain ⟨w,hw,hws,hwv⟩ := convexHull_range_coeffs ecsP y hy
  let s : ℤ := 1-∑ j,z j
  have yy (j:Fin 12) : y j=(z j:ℝ) := (congrFun hz j).symm
  have hs : (s:ℝ)=30*w 0 := by
    have E := ecs_coord_sum y w hws hwv
    simp_rw [yy] at E
    unfold s
    push_cast
    linarith
  have wb (i : Fin 13) : w i≤1 := by
    rw [←hws]
    exact Finset.single_le_sum (fun j _=>hw j) (mem_univ i)
  have hs0 : 0≤s := by exact_mod_cast (show (0:ℝ)≤s by rw [hs]; exact mul_nonneg (by norm_num) (hw 0))
  have hs30 : s≤30 := by exact_mod_cast (show (s:ℝ)≤30 by rw [hs]; linarith [wb 0])
  have rel (j:Fin 12) : w j.succ = (z j:ℝ)+(s:ℝ)*(ecsA j.succ:ℝ)/30 := by
    have h := ecs_combination_apply w j
    rw [hwv,yy] at h
    rw [hs]
    linarith
  by_cases h0 : s=0
  · right
    have hzero : w 0=0 := by rw [h0,Int.cast_zero] at hs; linarith
    have W : (∑ j : Fin 12,w j.succ)=1 := by simpa [Fin.sum_univ_succ,hzero] using hws
    have ex : ∃ j : Fin 12,0<w j.succ := by
      by_contra! H
      have Z : (∑ j : Fin 12,w j.succ)=0 :=
        Finset.sum_eq_zero (fun j _=>le_antisymm (H j) (hw j.succ))
      linarith
    obtain ⟨j,hj⟩ := ex
    have zpos : 0<z j := by
      have R := rel j
      simp [h0] at R
      exact_mod_cast R ▸ hj
    have zi : z j=1 := by
      have R := rel j
      simp [h0] at R
      have T : (z j:ℝ)≤1 := R ▸ wb j.succ
      exact le_antisymm (by exact_mod_cast T) (by omega)
    have wj : w j.succ=1 := by simpa [h0,zi] using rel j
    refine ⟨j.succ,?_⟩
    ext k
    by_cases K : j=k
    · subst k
      rw [yy,zi]
      simp [ecsP]
    · have hleft : w k.succ+w j.succ≤1 := by
        rw [←hws,←Finset.sum_pair (show k.succ≠j.succ by exact fun H=>K (Fin.succ_injective _ H).symm)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact subset_univ _
        · intro i _ _
          exact hw i
      have wk : w k.succ=0 := le_antisymm (by linarith) (hw k.succ)
      have R := rel k
      simp [h0,wk] at R
      simp [ecsP,K,yy,←R]
  by_cases h30 : s=30
  · right
    have w0 : w 0=1 := by rw [h30] at hs; norm_num at hs; linarith
    have W : (∑ j : Fin 12,w j.succ)=0 := by
      rw [Fin.sum_univ_succ,w0] at hws
      linarith
    have hz0 (j:Fin 12) : w j.succ=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hw j.succ)).mp W j (mem_univ j)
    refine ⟨0,?_⟩
    ext j
    rw [←hwv,ecs_combination_apply,hz0,w0]
    simp [ecsP]
  have lower (i : Fin 13) : (((s*(ecsA i:ℤ))%30:ℤ):ℝ)/30≤w i := by
    rw [←ecs_frac_at_s]
    refine Fin.cases ?_ (fun j=>?_) i
    · have E : ecsA 0=1 := by decide
      simp only [E,Nat.cast_one,mul_one]
      have T : (s:ℝ)/30=w 0 := (div_eq_iff (by norm_num)).2 (by linarith)
      rw [T]
      unfold Int.fract
      have Q : (0:ℝ)≤(⌊w 0⌋:ℤ) := by exact_mod_cast Int.floor_nonneg.mpr (hw 0)
      linarith
    · rw [←Int.fract_add_intCast _ (z j)]
      have H : (s:ℝ)*(ecsA j.succ:ℝ)/30+(z j:ℝ)=w j.succ := by
        linarith [rel j]
      rw [H]
      unfold Int.fract
      have Q' : (0:ℝ)≤(⌊w j.succ⌋:ℤ) := by exact_mod_cast Int.floor_nonneg.mpr (hw _)
      linarith
  by_cases h1 : s=1
  · left
    have ab (i : Fin 13) : (ecsA i:ℤ)<30 := by fin_cases i <;> decide
    have lower' (i : Fin 13) : (ecsA i:ℝ)/30≤w i := by
      simpa [h1,Int.emod_eq_of_lt (Int.natCast_nonneg _) (ab i)] using lower i
    have C : (∑ i,ecsA i)=30 := by decide +kernel
    have CR : (∑ i,(ecsA i:ℝ))=30 := by exact_mod_cast C
    have E : ∑ i,(w i-(ecsA i:ℝ)/30)=0 := by
      rw [Finset.sum_sub_distrib,hws,←Finset.sum_div,CR]
      norm_num
    have wi (i : Fin 13) : w i=(ecsA i:ℝ)/30 := by
      have H := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sub_nonneg.mpr (lower' j))).mp E i (mem_univ i)
      linarith
    ext j
    rw [←hwv,ecs_combination_apply,wi,wi]
    have a0 : ecsA 0=1 := by decide
    simp only [a0,Nat.cast_one,Pi.zero_apply]
    ring
  · let k : Fin 30 := ⟨s.toNat,by omega⟩
    have E : (k.val:ℤ)=s := Int.toNat_of_nonneg hs0
    have h := ecs_terminal_residue_check k (by omega : 2≤k.val)
    rw [E] at h
    have Q : (30:ℝ) < ∑ i, (((s*(ecsA i:ℤ))%30:ℤ):ℝ) := by exact_mod_cast h
    have B := Finset.sum_le_sum (s:=univ) (fun i _=>lower i)
    rw [hws,←Finset.sum_div] at B
    have U := (div_le_iff₀ (show (0:ℝ)<30 by norm_num)).mp B
    linarith

#print axioms ecs_terminal_forward
end OSP.CSS
