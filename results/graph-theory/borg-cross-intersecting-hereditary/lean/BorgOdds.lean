import BorgWalsh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
namespace OSP.Borg
open scoped BigOperators
open Matrix LinearMap
noncomputable section
open Classical

theorem eigenspace_count {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I I ℝ) (hM : M.IsHermitian) (v : J → I → ℝ) (hvi : LinearIndependent ℝ v)
    (c : ℝ) (hv : ∀ j, M *ᵥ v j = c • v j) :
    Fintype.card J ≤ (Finset.univ.filter fun i => hM.eigenvalues₀ i=c).card := by
  let T := Matrix.toEuclideanLin M
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have heq := hT.card_filter_eigenvalues_eq finrank_euclideanSpace c
  change (Finset.univ.filter fun i => hM.eigenvalues₀ i=c).card =
    Module.finrank ℝ (Module.End.eigenspace T c) at heq
  rw [heq]
  let L : EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) := WithLp.linearEquiv 2 ℝ _
  let w : J → Module.End.eigenspace T c := fun j =>
    ⟨L.symm (v j),Module.End.mem_eigenspace_iff.mpr (by
      rw [Matrix.toEuclideanLin_apply]
      change WithLp.toLp 2 (M *ᵥ v j) = c • WithLp.toLp 2 (v j)
      rw [hv]; rfl)⟩
  have hin : LinearIndependent ℝ w := LinearIndependent.of_comp
    (L.toLinearMap.comp (Module.End.eigenspace T c).subtype) (by exact hvi)
  exact hin.fintype_card_le_finrank

theorem sum_eigenvalues₀ {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (hM : M.IsHermitian) :
    (∑ j, hM.eigenvalues₀ j) = M.trace := by
  rw [hM.trace_eq_sum_eigenvalues]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm
  exact (Fintype.sum_equiv e (fun i => hM.eigenvalues i) (fun j => hM.eigenvalues₀ j) (fun i => rfl)).symm

theorem sum_eigenvalues₀_sq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (hM : M.IsHermitian) :
    (∑ j, (hM.eigenvalues₀ j)^2) = (M*M).trace := by
  let U := Star.star hM.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have hF : F M = Matrix.diagonal hM.eigenvalues := hM.conjStarAlgAut_star_eigenvectorUnitary
  have tr (D : Matrix I I ℝ) : (F D).trace = D.trace := by
    dsimp [F]
    rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  have hh : (M*M).trace = ∑ j, (hM.eigenvalues j)^2 := by
    rw [← tr (M*M),map_mul,hF,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    simp only [pow_two]
  rw [hh]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm
  exact (Fintype.sum_equiv e (fun i => (hM.eigenvalues i)^2) (fun j => (hM.eigenvalues₀ j)^2) (fun i => rfl)).symm

#print axioms eigenspace_count
#print axioms sum_eigenvalues₀_sq
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators
open Matrix Finset
noncomputable section
open Classical

theorem finite_cauchy {I : Type*} (S : Finset I) (f : I → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ (S.card:ℝ)*(∑ i ∈ S, (f i)^2) := by
  by_cases hS : S.Nonempty
  · let C : ℝ := S.card
    let m : ℝ := (∑ i ∈ S, f i)/C
    have hC : 0<C := by dsimp [C]; exact_mod_cast Finset.card_pos.mpr hS
    have hm : m*C=∑ i ∈ S, f i := by dsimp [m]; field_simp
    have hh : 0 ≤ ∑ i ∈ S, (f i-m)^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hh' : ∑ i ∈ S, (f i-m)^2 = (∑ i ∈ S, (f i)^2)-2*m*(∑ i ∈ S, f i)+C*m^2 := by
      simp only [show ∀ i, (f i-m)^2=(f i)^2-2*m*f i+m^2 from fun i => by ring,
        Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,C]
    rw [hh',← hm] at hh
    rw [← hm]
    nlinarith only [mul_nonneg hC.le hh]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

theorem finite_eigenvalue_stats {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℝ) (u bound : ℝ) (a b : ℕ)
    (hSum : (∑ i, f i)=0) (hSq : (∑ i, (f i)^2) ≤ bound)
    (ha : a ≤ (Finset.univ.filter fun i => f i=1-u).card)
    (hb : b ≤ (Finset.univ.filter fun i => f i= -u).card) :
    ∃ m : ℕ, Fintype.card I=a+b+m ∧
      (m=0 → (a:ℝ)*(1-u)-(b:ℝ)*u=0) ∧
      (a:ℝ)*(1-u)^2+(b:ℝ)*u^2 ≤ bound ∧
      ((b:ℝ)*u-(a:ℝ)*(1-u))^2 ≤ (m:ℝ)*(bound-((a:ℝ)*(1-u)^2+(b:ℝ)*u^2)) := by
  obtain ⟨A,hA,ca⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨B,hB,cb⟩ := Finset.exists_subset_card_eq hb
  let C := Finset.univ \ (A∪B)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i ha hb
    have hl := (Finset.mem_filter.mp (hA ha)).2
    have hr := (Finset.mem_filter.mp (hB hb)).2
    linarith only [hl,hr]
  have hcard : Fintype.card I=a+b+C.card := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A∪B))
    rw [Finset.card_union_of_disjoint hAB,ca,cb,Finset.card_univ] at hh
    change C.card+(a+b)=_ at hh
    omega
  have hadd (g : I → ℝ) : (∑ i, g i)=(∑ i ∈ A,g i)+(∑ i ∈ B,g i)+(∑ i ∈ C,g i) := by
    have hh := Finset.sum_sdiff (f := g) (Finset.subset_univ (A∪B))
    rw [Finset.sum_union hAB] at hh
    change (∑ i ∈ C,g i)+_=_ at hh
    linarith only [hh]
  have hLa {g : ℝ → ℝ} : (∑ i ∈ A,g (f i))=(a:ℝ)*g (1-u) := by
    rw [Finset.sum_congr rfl (fun i hi => congrArg g (Finset.mem_filter.mp (hA hi)).2)]
    simp [ca]
  have hLb {g : ℝ → ℝ} : (∑ i ∈ B,g (f i))=(b:ℝ)*g (-u) := by
    rw [Finset.sum_congr rfl (fun i hi => congrArg g (Finset.mem_filter.mp (hB hi)).2)]
    simp [cb]
  have hR : (∑ i ∈ C,f i)=(b:ℝ)*u-(a:ℝ)*(1-u) := by
    have h₁ : (∑ i ∈ A,f i)=(a:ℝ)*(1-u) := hLa (g := id)
    have h₂ : (∑ i ∈ B,f i)=(b:ℝ)*(-u) := hLb (g := id)
    rw [hadd f,h₁,h₂] at hSum
    linarith only [hSum]
  have hD : (∑ i ∈ C,(f i)^2) ≤ bound-((a:ℝ)*(1-u)^2+(b:ℝ)*u^2) := by
    rw [hadd (fun x => (f x)^2),hLa (g := fun x => x^2),hLb (g := fun x => x^2),neg_sq] at hSq
    linarith only [hSq]
  refine ⟨C.card,hcard,?_ ,?_ ,?_⟩
  · intro h
    rw [Finset.card_eq_zero.mp h, Finset.sum_empty] at hR
    linarith only [hR]
  · have hnn : 0 ≤ ∑ i ∈ C,(f i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith only [hD,hnn]
  · have hh := finite_cauchy C f
    rw [hR] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))

#print axioms finite_eigenvalue_stats
end
end OSP.Borg
namespace OSP.Borg
open scoped BigOperators
noncomputable section

theorem numeric_odds (N a b s u m : ℝ) (ha : 0<a) (hb : 0<b) (hs : 0≤s)
    (hu : 0<u) (hu' : u<1) (hm : 0≤m) (hN : N=a+b+m)
    (h0 : m=0 → a*(1-u)-b*u=0)
    (htrace : a*(1-u)^2+b*u^2 ≤ 2*s*u*(1-u))
    (hcs : (b*u-a*(1-u))^2 ≤ m*(2*s*u*(1-u)-(a*(1-u)^2+b*u^2))) :
    (N-s)*Real.sqrt (a*b) ≤ s*Real.sqrt ((N-a)*(N-b)) := by
  have hN0 : 0<N := by linarith only [ha,hb,hm,hN]
  have hU : 0<1-u := sub_pos.mpr hu'
  have hNa : 0<N-a := by linarith only [hN,hb,hm]
  have hNb : 0<N-b := by linarith only [hN,ha,hm]
  let x := Real.sqrt (a*b)
  let y := Real.sqrt ((N-a)*(N-b))
  have hx : 0<x := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hy : 0<y := Real.sqrt_pos.mpr (mul_pos hNa hNb)
  have hxx : x^2=a*b := Real.sq_sqrt (mul_pos ha hb).le
  have hyy : y^2=(N-a)*(N-b) := Real.sq_sqrt (mul_pos hNa hNb).le
  have hid : (y-x)*(y+x)=N*m := by linear_combination hyy-hxx+N*hN
  change (N-s)*x ≤ s*y
  by_cases hm0 : m=0
  · have he := h0 hm0
    have hNu : a=N*u := by linear_combination he - u*hN-u*hm0
    have hNb' : b=N*(1-u) := by linear_combination -hNu-hN-hm0
    have hSS : N*u*(1-u)≤2*s*u*(1-u) := by
      convert htrace using 1
      linear_combination -(1-u)^2*hNu-u^2*hNb'
    have hs' : N≤2*s := by
      apply le_of_mul_le_mul_right _ (mul_pos hu hU)
      simpa only [mul_assoc] using hSS
    have hxy : x=y := by
      apply (sq_eq_sq₀ hx.le hy.le).mp
      rw [hxx,hyy]
      linear_combination -N*hN-N*hm0
    rw [← hxy]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs']) hx.le
  · have hm' : 0<m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hgap : 0<y-x := by
      apply pos_of_mul_pos_left _ (show 0≤y+x by positivity)
      rw [hid]
      positivity
    let A := a*(N-b)*(1-u)^2
    let B := b*(N-a)*u^2
    have hA : 0≤A := by dsimp [A]; positivity
    have hB : 0≤B := by dsimp [B]; positivity
    have hsum : A+B ≤ (2*s*m+2*a*b)*u*(1-u) := by
      dsimp [A,B]
      nlinarith only [hcs,show
        a*(N-b)*(1-u)^2 + b*(N-a)*u^2 =
          (b*u-a*(1-u))^2 + m*(a*(1-u)^2+b*u^2) + 2*a*b*u*(1-u) by
        linear_combination (a*(1-u)^2+b*u^2)*hN]
    have hprod : A*B = (x*y*u*(1-u))^2 := by
      dsimp [A,B]
      linear_combination -(u^2*(1-u)^2)*(y^2*hxx+a*b*hyy)
    have hAM : 2*(x*y*u*(1-u)) ≤ A+B := by
      apply (sq_le_sq₀ (by positivity) (add_nonneg hA hB)).mp
      nlinarith only [sq_nonneg (A-B),hprod]
    have ht : (2*x*y)*(u*(1-u)) ≤ (2*s*m+2*a*b)*(u*(1-u)) := by
      simpa only [mul_assoc] using hAM.trans hsum
    have ht' := le_of_mul_le_mul_right ht (mul_pos hu hU)
    have hr : x*(y-x) ≤ s*m := by nlinarith only [ht',hxx]
    have hrr : (N*x)*(y-x) ≤ (s*(y+x))*(y-x) := by
      have hh := mul_le_mul_of_nonneg_right hr hN0.le
      nlinarith only [hh,show (s*(y+x))*(y-x) = s*N*m by rw [show (s*(y+x))*(y-x)=s*((y-x)*(y+x)) by ring,hid]; ring]
    have hh := le_of_mul_le_mul_right hrr hgap
    nlinarith only [hh]

#print axioms numeric_odds
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators symmDiff
open Finset Matrix
noncomputable section
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def centeredMatrix (H U : Finset (Finset ι)) : Matrix ↥H ↥H ℝ :=
  fun X Y => centered U (X.1 ∆ Y.1)

theorem centeredMatrix_hermitian (H U : Finset (Finset ι)) : (centeredMatrix H U).IsHermitian := by
  ext X Y
  change Star.star (centered U (Y.1 ∆ X.1)) = centered U (X.1 ∆ Y.1)
  rw [star_trivial,symmDiff_comm]

theorem centeredMatrix_trace (H U : Finset (Finset ι)) : (centeredMatrix H U).trace = 0 := by
  simp [Matrix.trace,Matrix.diag, centeredMatrix,centered]

theorem centeredMatrix_trace_sq (H U : Finset (Finset ι)) :
    ((centeredMatrix H U)*(centeredMatrix H U)).trace ≤
      (2*bestStar H:ℝ)*(((U.card:ℝ)/cubeSize ι)*(1-(U.card:ℝ)/cubeSize ι)) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,centeredMatrix]
  have he (X Y : ↥H) : centered U (X.1 ∆ Y.1) * centered U (Y.1 ∆ X.1) =
      (centered U (X.1 ∆ Y.1))^2 := by rw [symmDiff_comm Y.1 X.1,pow_two]
  simp only [he]
  have hh (X : ↥H) : (∑ Y : ↥H, (centered U (X.1 ∆ Y.1))^2) = ∑ Y ∈ H, (centered U (X.1 ∆ Y))^2 :=
    (Finset.sum_subtype H (fun _ => Iff.rfl) (fun Y => (centered U (X.1 ∆ Y))^2)).symm
  simp only [hh]
  rw [← Finset.sum_subtype H (fun _ => Iff.rfl) (fun X => ∑ Y ∈ H, (centered U (X ∆ Y))^2)]
  exact centered_square_sum H U

theorem centeredMatrix_action (H U : Finset (Finset ι)) (v : Finset ι → ℝ) (X : ↥H) :
    (centeredMatrix H U *ᵥ (fun Y : ↥H => v Y.1)) X =
      (∑ Y ∈ H, coeff U (X.1 ∆ Y)*v Y)-(U.card:ℝ)/cubeSize ι*v X.1 := by
  simp only [Matrix.mulVec,dotProduct, centeredMatrix]
  rw [← Finset.sum_subtype H (fun _ => Iff.rfl) (fun Y => centered U (X.1 ∆ Y)*v Y)]
  have h (Y : Finset ι) : centered U (X.1 ∆ Y)*v Y =
      coeff U (X.1 ∆ Y)*v Y-(if Y=X.1 then (U.card:ℝ)/cubeSize ι*v X.1 else 0) := by
    by_cases hY : Y=X.1
    · subst Y
      simp [centered,coeff_empty]
    · have hE : X.1 ≠ Y := Ne.symm hY
      simp [centered,hY,hE]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq',X.2,if_true]

theorem upClosure_proper (A B : Finset (Finset ι)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hab : Cross A B) :
    0 < (upClosure A).card ∧ (upClosure A).card < Fintype.card (Finset ι) := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hmem : a ∈ upClosure A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,Subset.rfl⟩
  have hnot : ∅ ∉ upClosure A := by
    intro h
    obtain ⟨x,hx,hsub⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨i,hi⟩ := hab x hx b hb
    exact Finset.notMem_empty i (hsub (Finset.mem_inter.mp hi).1)
  refine ⟨Finset.card_pos.mpr ⟨a,hmem⟩,?_⟩
  rw [← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun h => hnot (h ▸ Finset.mem_univ _)⟩)

theorem two_family_odds (H A B : Finset (Finset ι)) (hH : Hereditary H)
    (hA : A ⊆ H) (hB : B ⊆ H) (hab : Cross A B) :
    ((H.card:ℝ)-bestStar H)*Real.sqrt ((A.card:ℝ)*B.card) ≤
      (bestStar H:ℝ)*Real.sqrt (((H.card:ℝ)-A.card)*((H.card:ℝ)-B.card)) := by
  by_cases h₀ : A.Nonempty ∧ B.Nonempty
  · let U := upClosure A
    let M := centeredMatrix H U
    let hM := centeredMatrix_hermitian H U
    let u := (U.card:ℝ)/cubeSize ι
    have hu : 0<u := div_pos (by exact_mod_cast (upClosure_proper A B h₀.1 h₀.2 hab).1) cubeSize_pos
    have hu' : u<1 := (div_lt_one cubeSize_pos).2 (by unfold cubeSize; exact_mod_cast (upClosure_proper A B h₀.1 h₀.2 hab).2)
    have ha : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr h₀.1
    have hb : (0:ℝ)<B.card := by exact_mod_cast Finset.card_pos.mpr h₀.2
    have haMult : A.card ≤ (Finset.univ.filter fun i => hM.eigenvalues₀ i=1-u).card := by
      rw [← Fintype.card_coe]
      apply eigenspace_count M hM _ (cubeVec_independent H A hA true)
      intro j
      funext X
      rw [centeredMatrix_action,vec_eigens_one H A hH hA _ j.2]
      change cubeVec true j.1 X.1-u*cubeVec true j.1 X.1=(1-u)*cubeVec true j.1 X.1
      ring
    have hbMult : B.card ≤ (Finset.univ.filter fun i => hM.eigenvalues₀ i= -u).card := by
      rw [← Fintype.card_coe]
      apply eigenspace_count M hM _ (cubeVec_independent H B hB false)
      intro j
      funext X
      rw [centeredMatrix_action,vec_eigens_zero H A B hH hB hab _ j.2]
      change 0-u*cubeVec false j.1 X.1=(-u)*cubeVec false j.1 X.1
      ring
    have ht0 := (sum_eigenvalues₀ M hM).trans (centeredMatrix_trace H U)
    have ht2 : (∑ j, (hM.eigenvalues₀ j)^2) ≤ (2*bestStar H:ℝ)*u*(1-u) := by
      rw [sum_eigenvalues₀_sq]
      simpa only [mul_assoc] using centeredMatrix_trace_sq H U
    obtain ⟨m,hm,hzero,htrace,hcs⟩ :=
      finite_eigenvalue_stats hM.eigenvalues₀ u _ A.card B.card ht0 ht2 haMult hbMult
    have hcard : (H.card:ℝ)=A.card+B.card+(m:ℝ) := by
      norm_cast
      simpa using hm
    exact numeric_odds _ _ _ _ _ _ ha hb (Nat.cast_nonneg _) hu hu' (Nat.cast_nonneg m)
      hcard (fun hm => hzero (by exact_mod_cast hm)) htrace hcs
  · rcases not_and_or.mp h₀ with h|h
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp <;> positivity
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp <;> positivity

#print axioms two_family_odds
end
end OSP.Borg
