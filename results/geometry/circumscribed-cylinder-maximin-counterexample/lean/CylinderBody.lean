import CylinderScalar
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
namespace OSP.Cylinder
noncomputable section
abbrev V := Fin 3 → ℝ
def e (i : Fin 3) : V := fun j => if j=i then 1 else 0
def Axes : Set V := {x | ∃ (i : Fin 3) (a : ℝ), (a=1 ∨ a = -1) ∧ x=a • e i}
def Cube : Set V := {x | ∀ i, |x i|≤t}
def body : Set V := convexHull ℝ (Axes ∪ Cube)
def halfspaces : Set V := {x | ∀ i j : Fin 3, i≠j → |x i|+s*|x j|≤1}

theorem zero_body : (0 : V) ∈ body := by
  apply subset_convexHull ℝ
  right
  intro i
  norm_num [t]

theorem axes_mem_body {i : Fin 3} {a : ℝ} (ha : a=1 ∨ a = -1) : a • e i ∈ body :=
  subset_convexHull ℝ _ (Or.inl ⟨i,a,ha,rfl⟩)

theorem cube_mem_body {x : V} (hx : ∀ i, |x i|≤t) : x ∈ body :=
  subset_convexHull ℝ _ (Or.inr hx)

theorem convex_halfspaces : Convex ℝ halfspaces := by
  intro x hx y hy a b ha hb hab i j hij
  change |a*x i+b*y i| + s*|a*x j+b*y j| ≤ 1
  have hs : 0 ≤ s := by norm_num [s]
  have h (k : Fin 3) : |a*x k+b*y k| ≤ a*|x k|+b*|y k| := by
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using (abs_add_le (a*x k) (b*y k))
  calc
    _ ≤ (a*|x i|+b*|y i|)+s*(a*|x j|+b*|y j|) := add_le_add (h i) (mul_le_mul_of_nonneg_left (h j) hs)
    _ = a*(|x i|+s*|x j|)+b*(|y i|+s*|y j|) := by ring
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hx i j hij) ha) (mul_le_mul_of_nonneg_left (hy i j hij) hb)
    _ = _ := by linarith

theorem body_subset_halfspaces : body ⊆ halfspaces := by
  apply convexHull_min ?_ convex_halfspaces
  rintro x (⟨k,a,ha,rfl⟩|hx) i j hij
  · rcases ha with rfl|rfl <;> by_cases hi : i=k <;> by_cases hj : j=k
    · exact (hij (hi.trans hj.symm)).elim
    · norm_num [e,hi,hj,s]
    · norm_num [e,hi,hj,s]
    · norm_num [e,hi,hj,s]
    · exact (hij (hi.trans hj.symm)).elim
    · norm_num [e,hi,hj,s]
    · norm_num [e,hi,hj,s]
    · norm_num [e,hi,hj,s]
  · have hi := hx i
    have hj := hx j
    unfold s t at *
    linarith

theorem sorting3 (x : V) : ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧
    x k≤x j ∧ x j≤x i := by
  rcases le_total (x 0) (x 1) with h|h
  · rcases le_total (x 2) (x 0) with h2|h2
    · exact ⟨1,0,2,by decide,by decide,by decide,h2,h⟩
    · rcases le_total (x 2) (x 1) with h3|h3
      · exact ⟨1,2,0,by decide,by decide,by decide,h2,h3⟩
      · exact ⟨2,1,0,by decide,by decide,by decide,h,h3⟩
  · rcases le_total (x 2) (x 1) with h2|h2
    · exact ⟨0,1,2,by decide,by decide,by decide,h2,h⟩
    · rcases le_total (x 2) (x 0) with h3|h3
      · exact ⟨0,2,1,by decide,by decide,by decide,h2,h3⟩
      · exact ⟨2,0,1,by decide,by decide,by decide,h,h3⟩

theorem fin3_exhaust (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (l : Fin 3) : l=i ∨ l=j ∨ l=k := by
  revert i j k l
  decide

theorem sign_choice (x : V) :
    ∃ σ : V, (∀ i, σ i=1 ∨ σ i= -1) ∧ ∀ i, σ i*|x i|=x i := by
  refine ⟨fun i => if 0≤x i then 1 else -1,?_ ,?_⟩
  · intro i; dsimp; split <;> simp
  · intro i
    dsimp
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]

theorem halfspaces_subset_body : halfspaces ⊆ body := by
  intro x hx
  obtain ⟨i,j,k,hij,hik,hjk,hkj,hji⟩ := sorting3 (fun i => |x i|)
  obtain ⟨σ,hσ,hsx⟩ := sign_choice x
  have hs (l : Fin 3) : |σ l|=1 := by rcases hσ l with H|H <;> rw [H] <;> norm_num
  let a : V := σ i • e i
  let b : V := fun l => if l=k then 0 else t*σ l
  let c : V := fun l => t*σ l
  let w : Fin 4 → ℝ := ![1-|x i|-s*|x j|, |x i|-|x j|, (|x j|-|x k|)/t, |x k|/t]
  let f : Fin 4 → V := ![0,a,b,c]
  have ht : 0 < t := by norm_num [t]
  have hm : ∑ q : Fin 4, w q • f q ∈ body := (convex_convexHull ℝ _).sum_mem (t:=Finset.univ) (by
    intro q _
    fin_cases q
    · change 0≤1-|x i|-s*|x j|; have h := hx i j hij; linarith
    · exact sub_nonneg.mpr hji
    · exact div_nonneg (sub_nonneg.mpr hkj) ht.le
    · exact div_nonneg (abs_nonneg _) ht.le) (by
    simp [Fin.sum_univ_four,w,s,t]
    ring) (by
    intro q _
    fin_cases q
    · exact zero_body
    · exact axes_mem_body (hσ i)
    · apply cube_mem_body
      intro l
      change |if l=k then 0 else t*σ l|≤t
      split <;> simp [abs_mul,abs_of_nonneg ht.le,hs,ht.le]
    · apply cube_mem_body
      intro l
      change |t*σ l|≤t
      simp [abs_mul,abs_of_nonneg ht.le,hs])
  have heq : ∑ q : Fin 4, w q • f q = x := by
    ext l
    simp [Fin.sum_univ_four,w,f,a,b,c,e, Pi.smul_apply]
    rcases fin3_exhaust i j k hij hik hjk l with hl|hl|hl
    · rw [hl,if_neg hik,if_pos rfl]
      convert hsx i using 1 <;> norm_num [t] <;> ring
    · rw [hl,if_neg hij.symm, if_neg hjk]
      convert hsx j using 1 <;> norm_num [t] <;> ring
    · rw [hl,if_neg hik.symm,if_pos rfl]
      convert hsx k using 1 <;> norm_num [t] <;> ring
  rwa [heq] at hm

theorem actual_body : body = halfspaces :=
  Set.Subset.antisymm body_subset_halfspaces halfspaces_subset_body

#print axioms actual_body
#print axioms body_subset_halfspaces
end
end OSP.Cylinder
