import CSSCyclicWeighted
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace OSP.CSS
open scoped BigOperators
open Finset

noncomputable def radiusScale {ι : Type*} [Fintype ι] (A : ι→ℕ) (c : ι→ℝ) : ℝ :=
  ((∑ i,c i) - (∑ i,(A i:ℝ)*c i^2)/(∑ i,(A i:ℝ)*c i))/2

theorem mass_scale {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (S : Set E) (hS : Convex ℝ S) (hzero : (0:E)∈S) (v : ι→E) (hv : ∀ i,v i∈S)
    (w : ι→ℝ) (hw : ∀ i,0≤w i) (L : ℝ) (hL : (∑ i,w i)≤L) :
    ∃ y∈S, L • y = ∑ i,w i • v i := by
  have hs : 0≤∑ i,w i := Finset.sum_nonneg (fun i _=>hw i)
  by_cases hz : L=0
  · have hwz : ∀ i,w i=0 := by
      have H : (∑ i,w i)=0 := le_antisymm (hz ▸ hL) hs
      exact fun i=>(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hw i)).mp H i (mem_univ i)
    exact ⟨0,hzero,by simp [hwz]⟩
  · have hpos : 0<L := lt_of_le_of_ne (hs.trans hL) (Ne.symm hz)
    let weights : Option ι→ℝ := fun i=>i.elim (1-(∑ j,w j)/L) (fun j=>w j/L)
    let verts : Option ι→E := fun i=>i.elim 0 v
    have hn : ∀ i,0≤weights i := by
      intro i
      cases i with
      | none => exact sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by simpa using hL))
      | some j =>exact div_nonneg (hw j) hpos.le
    have hsum : ∑ i,weights i=1 := by
      rw [Fintype.sum_option]
      change (1-(∑ j,w j)/L)+(∑ j,w j/L)=1
      rw [←Finset.sum_div]
      ring
    have hym : (∑ i,weights i • verts i)∈S := hS.sum_mem (fun i _=>hn i) hsum
      (fun i _=>by cases i; exact hzero; exact hv _)
    refine ⟨_,hym,?_⟩
    rw [Fintype.sum_option]
    change L • ((1-(∑ j,w j)/L) • (0:E) + ∑ j,(w j/L) • v j) = _
    simp only [smul_zero,zero_add,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show L*(w i/L)=w i by field_simp]

theorem covers_from_positive_relation {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (L : AddSubgroup E) (p : ι→E) (A : ι→ℕ) (c : ι→ℝ)
    (hp : ∀ i,p i∈L) (hA : ∀ i,0<A i) (hc : ∀ i,0<c i)
    (hspan : Submodule.span ℝ (Set.range p)=⊤)
    (hrel : ∑ i,(A i:ℝ) • p i = 0) (x : E) :
    ∃ z∈L, ∃ y∈convexHull ℝ (Set.range (fun i => (c i)⁻¹ • p i)),
      x=z+radiusScale A c • y := by
  classical
  let v (i : ι) := (c i)⁻¹ • p i
  let S := convexHull ℝ (Set.range v)
  let D := ∑ i,(A i:ℝ)*c i
  have hD : 0<D := sum_pos (fun i _=>mul_pos (by exact_mod_cast hA i) (hc i)) univ_nonempty
  have vs (i : ι) : c i • v i=p i := by
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ (hc i).ne',one_smul]
  have hv (i : ι) : v i∈S := subset_convexHull ℝ _ (Set.mem_range_self i)
  have h0 : (0:E)∈S := by
    let w (i : ι) := ((A i:ℝ)*c i)/D
    refine mem_convexHull_of_exists_fintype w v
       (fun i=>div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc i).le) hD.le)
       ?_ (fun i=>Set.mem_range_self i) ?_
    · unfold w
      rw [←Finset.sum_div]
      exact div_self hD.ne'
    · have E : (∑ i,w i • v i)=D⁻¹ • (∑ i,(A i:ℝ) • p i) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        calc
          w i • v i = D⁻¹ • ((A i:ℝ) • (c i • v i)) := by
            simp only [smul_smul]
            congr 1
            unfold w
            ring
          _ = _ := by rw [vs i]
      rw [E,hrel,smul_zero]
  have hx : x∈Submodule.span ℝ (Set.range p) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℝ) (v:=p)).mp hx
  obtain ⟨t,ht⟩ := weighted_cyclic_bound A a c hA hc
  let b (i : ι) := a i+(A i:ℝ)*t
  let w (i : ι) := c i*Int.fract (b i)
  let z := ∑ i,⌊b i⌋ • p i
  have hz : z∈L := L.sum_mem (fun i _=>L.zsmul_mem (hp i) _)
  obtain ⟨y,hy,he⟩ := mass_scale S (convex_convexHull _ _) h0 v hv w
    (fun i=>mul_nonneg (hc i).le (Int.fract_nonneg _)) (radiusScale A c) ht
  refine ⟨z,hz,y,hy,?_⟩
  rw [he]
  have e' : (∑ i,w i • v i)=∑ i,Int.fract (b i) • p i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      w i • v i = Int.fract (b i) • (c i • v i) := by
        rw [show w i=Int.fract (b i)*c i by exact mul_comm _ _]
        exact (smul_smul (Int.fract (b i)) (c i) (v i)).symm
      _ = _ := by rw [vs i]
  rw [e',←Finset.sum_add_distrib]
  have R : (∑ i,(⌊b i⌋ • p i+Int.fract (b i) • p i))=∑ i,b i • p i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [←Int.cast_smul_eq_zsmul ℝ,←add_smul,add_comm,Int.fract_add_floor]
  rw [R]
  unfold b
  simp only [add_smul,Finset.sum_add_distrib,ha]
  have H : (∑ i,((A i:ℝ)*t) • p i)=0 := by
    simpa only [Finset.smul_sum,smul_smul,mul_comm t,smul_zero] using congrArg (fun v:E=>t • v) hrel
  rw [H,add_zero]

#print axioms covers_from_positive_relation
end OSP.CSS
