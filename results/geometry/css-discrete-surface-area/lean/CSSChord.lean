import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.AffineSpace.Independent

namespace OSP.CSS
open scoped BigOperators
open Finset

private theorem hull_weights {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (x : E) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = x := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hn,hs,he⟩
    let u : ι → ℝ := fun i => if i ∈ s then w i else 0
    have U : ∑ i, u i = ∑ i ∈ s, w i := by
      rw [← Finset.sum_subset (s.subset_univ) (fun i _ hi => by simp [u,hi])]
      exact Finset.sum_congr rfl (fun i hi => by simp [u,hi])
    have V : ∑ i, u i • v i = ∑ i ∈ s, w i • v i := by
      rw [← Finset.sum_subset (s.subset_univ) (fun i _ hi => by simp [u,hi])]
      exact Finset.sum_congr rfl (fun i hi => by simp [u,hi])
    exact ⟨u,fun i => by dsimp [u]; split_ifs with hi; exact hn i hi; exact le_rfl,
      U.trans hs,V.trans (by simpa [Finset.affineCombination_eq_linear_combination _ _ _ hs] using he)⟩
  · rintro ⟨w,hw,hs,rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw hs (fun i=>Set.mem_range_self i) rfl

/-- The intersection of a simplex with its vertex ray line is the indicated signed interval. -/
theorem simplex_radial_chord {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (b : ι → ℝ) (hv : AffineIndependent ℝ v)
    (hb : ∀ i, 0 < b i) (hbs : (∑ i,b i)=1) (hbz : (∑ i,b i • v i)=0)
    (j k : ι) (hkj : k ≠ j) (s : ℝ) :
    s • v j ∈ convexHull ℝ (Set.range v) ↔ - b j / (1-b j) ≤ s ∧ s ≤ 1 := by
  classical
  have hb1 : b j < 1 := by
    have hs' : b j + (∑ i ∈ univ.erase j, b i) = ∑ i,b i :=
      Finset.add_sum_erase _ _ (mem_univ j)
    have hp : 0 < ∑ i ∈ univ.erase j, b i :=
      Finset.sum_pos (fun i _=>hb i) ⟨k,mem_erase.mpr ⟨hkj,mem_univ k⟩⟩
    linarith
  have hd : 0 < 1-b j := sub_pos.mpr hb1
  let w (i : ι) : ℝ := (1-s)*b i + if i=j then s else 0
  have ws : (∑ i,w i)=1 := by
    simp [w,Finset.sum_add_distrib,← Finset.mul_sum,hbs]
  have wv : (∑ i,w i • v i)=s • v j := by
    have h : (∑ i,((1-s)*b i) • v i)=0 := by
      simp only [mul_smul,← Finset.smul_sum,hbz,smul_zero]
    simp only [w,add_smul,Finset.sum_add_distrib,h,zero_add]
    calc
      (∑ i,(if i=j then s else 0) • v i) = ∑ i,if i=j then s • v j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hij : i=j
        · subst i; simp
        · simp [hij]
      _ = s • v j := by simp
  have ww : w j=b j+s*(1-b j) := by simp [w]; ring
  rw [hull_weights]
  constructor
  · rintro ⟨u,hu,us,uv⟩
    have eq : u=w := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1
      hv u w us ws (by simp [Finset.affineCombination_eq_linear_combination _ _ _ us,
        Finset.affineCombination_eq_linear_combination _ _ _ ws,uv,wv])
    subst u
    constructor
    · apply (div_le_iff₀ hd).2
      linarith [show 0≤b j+s*(1-b j) from ww ▸ hu j]
    · have H : 0 ≤ (1-s)*b k := by simpa [w,hkj] using hu k
      linarith [(nonneg_of_mul_nonneg_left H (hb k))]
  · rintro ⟨lo,hi⟩
    refine ⟨w,?_,ws,wv⟩
    intro i
    by_cases hij : i=j
    · subst i
      rw [ww]
      linarith [(div_le_iff₀ hd).1 lo]
    · simpa [w,hij] using mul_nonneg (sub_nonneg.mpr hi) (hb i).le

/-- In primitive-vector units, the chord's length has this reciprocal. -/
theorem reciprocal_chord_formula {c b : ℝ} (hb : b<1) :
    (c⁻¹ * (1-(-b/(1-b))))⁻¹ = c*(1-b) := by
  have hn : 1-b ≠ 0 := (sub_pos.mpr hb).ne'
  have h : 1-(-b/(1-b)) = (1-b)⁻¹ := by field_simp; ring
  rw [h, mul_inv, inv_inv, inv_inv]

/-- Length of the chord in units of the selected nonzero ray vector. -/
noncomputable def chordInRayUnits {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (p : E) : ℝ :=
  sSup {t : ℝ | t • p ∈ S} - sInf {t : ℝ | t • p ∈ S}

theorem chord_in_primitive_ray {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (p : ι → E) (c b : ι → ℝ) (hc : ∀ i, 0 < c i)
    (hv : AffineIndependent ℝ (fun i => (c i)⁻¹ • p i))
    (hb : ∀ i, 0 < b i) (hbs : (∑ i,b i)=1)
    (hbz : (∑ i,b i • ((c i)⁻¹ • p i))=0)
    (j k : ι) (hkj : k ≠ j) :
    (chordInRayUnits (convexHull ℝ (Set.range (fun i => (c i)⁻¹ • p i))) (p j))⁻¹ =
      c j*(1-b j) := by
  classical
  let v (i : ι) := (c i)⁻¹ • p i
  have hcj : 0 < c j := hc j
  have hb1 : b j < 1 := by
    have hs' : b j + (∑ i ∈ univ.erase j, b i) = ∑ i,b i :=
      Finset.add_sum_erase _ _ (mem_univ j)
    have hp : 0 < ∑ i ∈ univ.erase j, b i :=
      Finset.sum_pos (fun i _=>hb i) ⟨k,mem_erase.mpr ⟨hkj,mem_univ k⟩⟩
    linarith
  have H : {t : ℝ | t • p j ∈ convexHull ℝ (Set.range v)} =
      Set.Icc ((-b j/(1-b j))/c j) (1/c j) := by
    ext t
    have e : t • p j = (t*c j) • v j := by
      simp only [v,smul_smul]
      rw [mul_assoc,mul_inv_cancel₀ hcj.ne',mul_one]
    change t • p j ∈ convexHull ℝ (Set.range v) ↔
      (-b j/(1-b j))/c j ≤ t ∧ t ≤ 1/c j
    rw [e,simplex_radial_chord v b hv hb hbs hbz j k hkj]
    rw [div_le_iff₀ hcj,le_div_iff₀ hcj]
  have hh : (-b j/(1-b j))/c j ≤ 1/c j := by
    have hl : -b j/(1-b j) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hb1)).2 (by linarith)
    exact div_le_div_of_nonneg_right hl hcj.le
  unfold chordInRayUnits
  rw [H,csSup_Icc hh,csInf_Icc hh]
  have hro : 1/c j - (-b j/(1-b j))/c j = (c j)⁻¹*(1-(-b j/(1-b j))) := by
    rw [one_div,div_eq_mul_inv]
    ring
  rw [hro,reciprocal_chord_formula hb1]

#print axioms simplex_radial_chord
#print axioms reciprocal_chord_formula
#print axioms chord_in_primitive_ray
end OSP.CSS
