import PalCircumcontactAggregate
import PalCircumcontactConclude

namespace OSP.PalCircumcontact
open Set Finset
open scoped BigOperators
noncomputable section

theorem pal_three_normalized (hPal : PlanarPal1921) (hSurface : CauchyMinkowski3)
    (hSteiner : SteinerTrianglesInPlane) (hTriangle : PlanarTriangleArea)
    (hSimplex : UnitSimplexVolume3)
    (K : Set Space) (hK : IsConvexBody3 K) (hWidth : MinWidthAtLeast K 1) :
    C569 ≤ volume3 K := by
  by_contra! hsmall
  obtain ⟨L,d,R,p,w,hL,hW,hVol,B⟩ :=
    normalized_counterexample_entry hPal hSurface K hK hWidth hsmall
  obtain ⟨hd,hdU,hr,hrU,hR0,hp,hRp,hpK,hwP,hE⟩ := phys_entry_hypotheses B
  have he : deficitSum p d<1 := B.E_hi.trans (by norm_num)
  let hM := actual_gramSolid p d hd hp he
  let V := volume3 (tetraOf p)
  let q := faceHeight p d hM w
  let h := stripWidth p d hM
  have hA := physical_aggregate_from_entry hSimplex hTriangle hSteiner hL hW B hM
  have hV := tetra_volume_gram hSimplex p d hd hp he
  have hS i := tetraFace_area_height hSimplex p d hd hp hM hE w i
  have hWidths i : h i∈Ioc (0:ℝ) 1 := by
    have hG := strip_width_valid p d R hd B.large_diam hdU hp w B.sum hRp B.balanced hM hE i
    exact ⟨(by norm_num : (0:ℝ)<1/2).trans hG.1,hG.2.le⟩
  have hSq i : (h i)^2≤(d^2/2)*(1+pairDeficit p d i-deficitSum p d/2-
      (normSq3 (offShape p d)-(offShape p d i)^2)/(1+deficitSum p d/2)) := by
    let t := offShape p d
    have heq : normSq3 t-(t i)^2=(t (i+1))^2+(t (i+2))^2 := by
      fin_cases i
      · change normSq3 t-(t 0)^2=(t 1)^2+(t 2)^2
        simp [normSq3,Fin.sum_univ_three]
        ring
      · change normSq3 t-(t 1)^2=(t 2)^2+(t 0)^2
        simp [normSq3,Fin.sum_univ_three]
        ring
      · change normSq3 t-(t 2)^2=(t 0)^2+(t 1)^2
        simp [normSq3,Fin.sum_univ_three]
    change (stripWidth p d hM i)^2≤(d^2/2)*(1+pairDeficit p d i-deficitSum p d/2-
      (normSq3 t-(t i)^2)/(1+deficitSum p d/2))
    rw [strip_width_sq p d hd hM i,heq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (actual_schur_columns p d R hd hp w B.sum hRp B.balanced hM hE i).2.1
  have H := conclude_published_circumcontact B V q h hV hS hWidths hSq (by simpa only [posPart] using hA)
  rw [hVol] at H
  exact (not_lt_of_ge H) hsmall

/-- The published 3D Pál lower bound, for literal Euclidean compact convex
bodies and any real positive lower bound on every directional width.
The five parameters are only classical external inputs. -/
theorem pal_three_dimensional_min_width (hPal : PlanarPal1921) (hSurface : CauchyMinkowski3)
    (hSteiner : SteinerTrianglesInPlane) (hTriangle : PlanarTriangleArea)
    (hSimplex : UnitSimplexVolume3)
    (K : Set Space) (hK : IsConvexBody3 K) (w : ℝ) (hw : 0<w)
    (hWidth : ∀ u : Space, ‖u‖=1 → w≤DirectionalWidth K u) :
    (569/2500:ℝ)*w^3≤volume3 K := by
  have hN : K.Nonempty := hK.2.2.mono interior_subset
  have hW : MinWidthAtLeast K w := (minWidth_iff_directional hK.1 hN w).2 hWidth
  exact pal_homogeneous_reduction
    (pal_three_normalized hPal hSurface hSteiner hTriangle hSimplex) K hK w hw hW

#print axioms pal_three_normalized
#print axioms pal_three_dimensional_min_width
end
end OSP.PalCircumcontact
