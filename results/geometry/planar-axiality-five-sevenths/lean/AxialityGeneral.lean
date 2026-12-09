import AxialityFrame
import Mathlib.Analysis.LocallyConvex.Separation
namespace OSP.Axiality
open MeasureTheory

def vertices (S : ℝ) : Set Point := {va,vertB,vertC S,vertD,vertE,vf S}

lemma boundary_support {Q : Set Point} (hQ : Convex ℝ Q) (hQc : IsClosed Q)
    (hQi : (interior Q).Nonempty) {O : Point} (hO : O∈frontier Q) :
    O∈Q ∧ ∃ n : Point, n≠0 ∧ ∀ p∈Q,coval O n p≤0 := by
  have hOm : O∈Q := by
    have h := hO.1
    rwa [hQc.closure_eq] at h
  obtain ⟨f,hf,hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hQ hO.2 hQi
  let n : Point := (f (1,0),f (0,1))
  have hval (p : Point) : f p = n.1*p.1+n.2*p.2 := by
    have e : p=p.1 • ((1,0):Point)+p.2 • ((0,1):Point) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    calc
      f p = f (p.1 • ((1,0):Point)+p.2 • ((0,1):Point)) := congrArg f e
      _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul,n]; ring
  refine ⟨hOm,n,?_,?_⟩
  · intro e
    apply hf
    apply ContinuousLinearMap.ext
    intro p
    rw [hval,e]
    simp
  · intro p hp
    have h := hle p hp
    rw [hval p,hval O] at h
    unfold coval
    linarith

lemma hex_top_in_convex {Q : Set Point} (hQ : Convex ℝ Q) {S : ℝ}
    (hA : va∈Q) (hB : vertB∈Q) (hC : vertC S∈Q) (hF : vf S∈Q)
    {p : Point} (hp : p∈hexChartClosed S) (hy : 0≤p.2) : p∈Q := by
  obtain ⟨⟨_,hy'⟩,hl,hr⟩ := hp
  rw [abs_of_nonneg hy] at hl hr
  let l := cSide S p.2
  let r := rSide S p.2
  have hlm : (l,p.2)∈Q := by
    have h := hQ hC hB (show 0≤1-p.2 by linarith) hy (by ring : 1-p.2+p.2=1)
    convert h using 1
    apply Prod.ext <;> simp [l,cSide,vertB,vertC,smul_eq_mul] <;> ring
  have hrm : (r,p.2)∈Q := by
    have h := hQ hF hA (show 0≤1-p.2 by linarith) hy (by ring : 1-p.2+p.2=1)
    convert h using 1
    apply Prod.ext <;> simp [r,rSide,va,vf,smul_eq_mul] <;> ring
  have hwidth : 0<r-l := by dsimp [r,l,rSide,cSide]; linarith
  have hl' : l≤p.1 := hl
  have hr' : p.1≤r := hr
  let t := (p.1-l)/(r-l)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hl') hwidth.le
  have ht' : t≤1 := (div_le_iff₀ hwidth).mpr (by linarith)
  have h := hQ hlm hrm (show 0≤1-t by linarith) ht (by ring : 1-t+t=1)
  convert h using 1
  apply Prod.ext
  · simp [t,smul_eq_mul]
    field_simp
    ring
  · simp [smul_eq_mul]; ring

lemma vertices_flipY {S : ℝ} {p : Point} (hp : p∈vertices S) : flipY p∈vertices S := by
  unfold vertices at hp ⊢
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp ⊢
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [flipY_coords,va,vertB,vertC,vertD,vertE,vf]

lemma hex_in_convex_body {Q : Set Point} {S : ℝ} (hQ : Convex ℝ Q) (hV : vertices S⊆Q) :
    hexChartClosed S⊆Q := by
  have top {K : Set Point} (hK : Convex ℝ K) (h : vertices S⊆K)
      {p : Point} (hp : p∈hexChartClosed S) (hy : 0≤p.2) : p∈K := by
    exact hex_top_in_convex hK (h (by simp [vertices])) (h (by simp [vertices]))
      (h (by simp [vertices])) (h (by simp [vertices])) hp hy
  intro p hp
  by_cases hy : 0≤p.2
  · exact top hQ hV hp hy
  · have hy' : 0≤(flipY p).2 := by rw [flipY_coords]; exact neg_nonneg.mpr (le_of_not_ge hy)
    have hp' : flipY p∈hexChartClosed S := by
      change p∈flipY ⁻¹' hexChartClosed S
      rwa [flipY_hex_closed]
    have hV' : vertices S⊆flipY ⁻¹' Q := fun x hx => hV (vertices_flipY hx)
    have h := top (flipY_preimage_convex hQ) hV' hp' hy'
    change flipY (flipY p)∈Q at h
    rwa [flipY_flipY] at h

def frameHomeomorph {a b : ℝ} (hu : a^2+b^2=1) (w : Point) : Point ≃ₜ Point where
  toFun := frame w a b
  invFun := fun p => rot a (-b) (p-w)
  left_inv := frame_inverse hu w
  right_inv := frame_inv_surj hu w
  continuous_toFun := by unfold frame rot; fun_prop
  continuous_invFun := by unfold rot; fun_prop

noncomputable def diagHomeomorph {L H : ℝ} (hL : L≠0) (hH : H≠0) : Point ≃ₜ Point where
  toFun := diagChart L H (0,0)
  invFun := diagChart L⁻¹ H⁻¹ (0,0)
  left_inv := by intro p; apply Prod.ext <;> simp [diagChart,← mul_assoc,hL,hH]
  right_inv := by intro p; apply Prod.ext <;> simp [diagChart,← mul_assoc,hL,hH]
  continuous_toFun := by unfold diagChart; fun_prop
  continuous_invFun := by unfold diagChart; fun_prop

lemma diag_preimage_convex {L H : ℝ} {Q : Set Point} (hQ : Convex ℝ Q) :
    Convex ℝ (diagChart L H (0,0) ⁻¹' Q) := by
  intro p hp q hq x y hx hy hxy
  have e : diagChart L H (0,0) (x • p+y • q)=
      x • diagChart L H (0,0) p+y • diagChart L H (0,0) q := by
    apply Prod.ext <;> simp [diagChart,smul_eq_mul] <;> ring
  change diagChart L H (0,0) (x • p+y • q)∈Q
  rw [e]
  exact hQ hp hq hx hy hxy

#print axioms boundary_support
#print axioms hex_in_convex_body

/-- Lassak (2002), §3, the lemma preceding Theorem 2, written in a Euclidean
frame: A,B and D,E are opposite length-L chords at heights ±H, C,F have
distance 2L on the axis. Relabel left and right so the right protrusion is
at least the left one; the normalized left endpoint is −(1+S)/2. -/
def LassakHexagon : Prop :=
  ∀ K : Set Point, Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ (w : Point) (a b L H S : ℝ), a^2+b^2=1 ∧ 0<L ∧ H≠0 ∧ 0≤S ∧ S≤1 ∧
      ∀ p∈vertices S, frame w a b (diagChart L H (0,0) p) ∈ frontier K

/-- Strict planar axiality bound, with the cited geometric inputs as
explicit arguments and no unproved scalar or geometric transition. -/
theorem planar_axiality_gt_five_sevenths
    (area : TriangleAreaFormula) (buda : BudaMislowTriangle)
    (goenka : GoenkaHorizontal) (lassak : LassakHexagon)
    {K : Set Point} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) (hKint : (interior K).Nonempty) :
    ∃ O v : Point, v≠0 ∧ (5/7)*(volume K).toReal <
      (volume (K∩axisMirrorAt O v ⁻¹' K)).toReal := by
  obtain ⟨w,a,b,L,H,S,hu,hL,hH,hS,hS',hBoundary⟩ := lassak K hKconv hKcomp hKint
  let P := frame w a b ⁻¹' K
  let Q := diagChart L H (0,0) ⁻¹' P
  let F := (diagHomeomorph hL.ne' hH).trans (frameHomeomorph hu w)
  have hPK : IsCompact P := frame_preimage_compact hu w hKcomp
  have hQK : IsCompact Q := (F.isCompact_preimage).mpr hKcomp
  have hQconv : Convex ℝ Q := diag_preimage_convex (frame_preimage_convex w hKconv)
  have hQi : (interior Q).Nonempty := by
    change (interior (F ⁻¹' K)).Nonempty
    rw [← F.preimage_interior]
    obtain ⟨x,hx⟩ := hKint
    refine ⟨F.symm x,?_⟩
    change F (F.symm x)∈interior K
    simpa only [Homeomorph.apply_symm_apply] using hx
  have hv : vertices S ⊆ frontier Q := by
    change vertices S ⊆ frontier (F ⁻¹' K)
    rw [← F.preimage_frontier]
    exact hBoundary
  have hSupp : VertexSupports S Q :=
    fun p hp => boundary_support hQconv hQK.isClosed hQi (hv hp)
  have hHex : hexChartClosed S⊆Q := hex_in_convex_body hQconv (fun p hp => (hSupp p hp).1)
  exact transport_frame_result hu w hKcomp.isClosed.measurableSet
    (no_small_axiality_in_chart area buda goenka hS hS' hL hH
      hPK.isClosed.measurableSet hPK.measure_ne_top hQconv hQK hHex hSupp)

#print axioms planar_axiality_gt_five_sevenths
end OSP.Axiality
