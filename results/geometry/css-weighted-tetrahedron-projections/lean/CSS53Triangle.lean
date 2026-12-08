import CSSCounterGeometry
import Mathlib.Algebra.Order.Round
namespace OSP.CSS53
open scoped BigOperators
open OSP.CSS

abbrev Plane := ℝ × ℝ

def zPlane : (ℤ × ℤ) →+ Plane where
  toFun z := (z.1,z.2)
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

def planeLattice : AddSubgroup Plane := zPlane.range

def triVerts (t : ℝ) : Fin 3 → Plane := ![(-1,1),(1,1),(0,-t)]
def tri (t : ℝ) : Set Plane := convexHull ℝ (Set.range (triVerts t))

lemma tri_sum (t : ℝ) (w : Fin 3 → ℝ) :
    (∑ i, w i • triVerts t i) = (-w 0+w 1, w 0+w 1-t*w 2) := by
  ext <;> simp [Fin.sum_univ_three,triVerts,smul_eq_mul] <;> ring

lemma tri_slice_upper (t aScale : ℝ) (haScale : 0≤aScale) (ht : 0<t) (p : Plane) (hp : p∈tri t) :
    (aScale • p).2 ≤ aScale ∧ |(aScale • p).1| * (1+t) ≤ (aScale • p).2+aScale*t := by
  obtain ⟨w,hw,hs,h⟩ := convexHull_range_coeffs _ p hp
  rw [tri_sum] at h
  rw [←h]
  change aScale*(w 0+w 1-t*w 2)≤aScale ∧ |aScale*(-w 0+w 1)| * (1+t)≤aScale*(w 0+w 1-t*w 2)+aScale*t
  simp only [Fin.sum_univ_three] at hs
  constructor
  · apply mul_le_of_le_one_right haScale
    nlinarith only [hs,hw 2,mul_nonneg ht.le (hw 2)]
  · rw [abs_mul,abs_of_nonneg haScale]
    have hb : |-w 0+w 1|≤w 0+w 1 := abs_le.mpr ⟨by linarith [hw 1],by linarith [hw 0]⟩
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity : 0≤1+t)) haScale
    have he : (w 0+w 1)*(1+t)=w 0+w 1-t*w 2+t := by nlinarith only [congrArg (t * ·) hs]
    rw [mul_assoc]
    calc
      _ ≤ aScale * ((w 0+w 1)*(1+t)) := hh
      _ = _ := by rw [he]; ring

lemma tri_slice_mem (t aScale x s : ℝ) (ht : 0<t) (haScale : 0<aScale) (hs : s≤aScale)
    (hx : |x| * (1+t) ≤ s+aScale*t) :
    ∃ p∈tri t, aScale • p=(x,s) := by
  let H : ℝ := (s+aScale*t)/(1+t)
  have hHlo : |x|≤H := (le_div_iff₀ (by positivity : 0<1+t)).2 hx
  have hHhi : H≤aScale := (div_le_iff₀ (by positivity : 0<1+t)).2 (by nlinarith only [hs])
  let w : Fin 3→ℝ := ![(H-x)/(2*aScale),(H+x)/(2*aScale),1-H/aScale]
  have hw : ∀ i,0≤w i := by
    have hh := abs_le.mp hHlo
    intro i
    fin_cases i
    · exact div_nonneg (by linarith only [hh.2]) (by positivity)
    · exact div_nonneg (by linarith only [hh.1]) (by positivity)
    · exact sub_nonneg.mpr ((div_le_iff₀ haScale).2 (by simpa using hHhi))
  have hsum : ∑ i,w i=1 := by simp [Fin.sum_univ_three,w]; field_simp <;> ring
  let p := ∑ i, w i • triVerts t i
  have hp : p∈tri t := by
    unfold tri
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i)
      hsum (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  refine ⟨p,hp,?_⟩
  dsimp [p]
  rw [tri_sum]
  ext <;> simp [w,H,smul_eq_mul] <;> field_simp <;> ring

noncomputable def threshold (t : ℝ) : ℝ := 1/2+1/(1+t)

theorem tri_covers_threshold (t : ℝ) (ht : 0<t) :
    ∀ P : Plane, ∃ z∈planeLattice, ∃ p∈tri t, P=z+threshold t • p := by
  intro P
  let aScale := threshold t
  have haScale : 0<aScale := by dsimp [aScale,threshold]; positivity
  let a : ℤ := round P.1
  let b : ℤ := ⌈P.2-aScale⌉
  let x : ℝ := P.1-a
  let s : ℝ := P.2-b
  have hs : s≤aScale := by dsimp [s,b]; linarith only [Int.le_ceil (P.2-aScale)]
  have hs' : aScale-1<s := by dsimp [s,b]; linarith only [Int.ceil_lt_add_one (P.2-aScale)]
  have hx : |x|≤1/2 := abs_sub_round P.1
  have he : (1+t)*aScale=(1+t)/2+1 := by dsimp [aScale,threshold]; field_simp <;> ring
  have hB : |x| * (1+t)≤s+aScale*t := by
    have hh := mul_le_mul_of_nonneg_right hx (by positivity : 0≤1+t)
    nlinarith only [hh,hs',he]
  obtain ⟨p,hp,hpe⟩ := tri_slice_mem t aScale x s ht haScale hs hB
  refine ⟨(a,b),⟨(a,b),rfl⟩,p,hp,?_⟩
  change P=((a:ℝ),(b:ℝ))+aScale•p
  rw [hpe]
  ext <;> simp [x,s] <;> ring

theorem tri_below_not_cover (t aScale : ℝ) (ht : 0<t) (haScale : 0≤aScale) (hlt : aScale<threshold t) :
    ∃ P : Plane, ∀ z∈planeLattice, ∀ p∈tri t, P≠z+aScale•p := by
  let δ : ℝ := min (1/2) ((threshold t-aScale)*(1+t)/2)
  have hd : 0<δ := lt_min (by norm_num) (by positivity)
  have hd' : δ≤(threshold t-aScale)*(1+t)/2 := min_le_right _ _
  have he : (1+t)*threshold t=(1+t)/2+1 := by unfold threshold; field_simp <;> ring
  refine ⟨(1/2,aScale-1+δ),?_⟩
  rintro z ⟨⟨a,b⟩,rfl⟩ p hp h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (1:ℝ)/2=(a:ℝ)+(aScale•p).1 at h1
  change aScale-1+δ=(b:ℝ)+(aScale•p).2 at h2
  have ⟨hvert, hhor⟩ := tri_slice_upper t aScale haScale ht p hp
  have hb : 0≤b := by
    by_contra! hneg
    have hb' : (b:ℝ)≤-1 := by exact_mod_cast (show b≤-1 by omega)
    linarith only [h2,hvert,hb',hd]
  have hax : (1:ℝ)/2≤|(aScale•p).1| := by
    by_cases hn : a≤0
    · have hn' : (a:ℝ)≤0 := by exact_mod_cast hn
      exact (show (1:ℝ)/2≤(aScale•p).1 by linarith only [h1,hn']).trans (le_abs_self _)
    · have hn' : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
      exact (show (1:ℝ)/2≤-(aScale•p).1 by linarith only [h1,hn']).trans (neg_le_abs _)
  have hh := mul_le_mul_of_nonneg_right hax (by positivity : 0≤1+t)
  have hbr : (0:ℝ)≤b := by exact_mod_cast hb
  have hd0 : 0<(threshold t-aScale)*(1+t) := by positivity
  nlinarith only [he,hh,hhor,h2,hbr,hd',hd0]

theorem tri_radius (t : ℝ) (ht : 0<t) : radius (tri t) planeLattice = threshold t := by
  unfold radius
  have hr := tri_covers_threshold t ht
  have hr₀ : 0≤threshold t := by unfold threshold; positivity
  refine le_antisymm (csInf_le ?_ ?_) (le_csInf ?_ ?_)
  · exact ⟨0,fun _ h => h.1⟩
  · exact ⟨hr₀,hr⟩
  · exact ⟨_,hr₀,hr⟩
  rintro aScale ⟨haScale,hcover⟩
  by_contra! h
  obtain ⟨P,hP⟩ := tri_below_not_cover t aScale ht haScale h
  obtain ⟨z,hz,p,hp,hx⟩ := hcover P
  exact hP z hz p hp hx

#print axioms tri_radius
end OSP.CSS53
