import BorsukSevenThinFacetNormals
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_project_nearest_facet {p : Fin 8 → E7} {w : Fin 8 → ℝ} {r : ℝ}
    (ha : AffineIndependent ℝ p) (hw : ∀ j,0<w j)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0) (hr : ∀ j,‖p j‖=r) :
    ∃ (i : Fin 8) (h : ℝ) (n : E7) (v : Fin 7 → ℝ),
      0<h ∧ ‖n‖=1 ∧ (∀ j,0<v j) ∧ (∑ j,v j=1) ∧
      (∑ j,v j • (p (i.succAbove j)-h • n)=0) ∧
      (∀ j,‖p (i.succAbove j)-h • n‖^2=r^2-h^2) ∧
      AffineIndependent ℝ (fun j : Fin 7 => p (i.succAbove j)-h • n) := by
  classical
  have ht : affineSpan ℝ (Set.range p)=⊤ := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [E7])
  let b : AffineBasis (Fin 8) ℝ E7 := ⟨p,ha,ht⟩
  obtain ⟨hs,ns,hp,hns,hinj,hcoord⟩ := seven_facet_normals b w hw hW hc
  obtain ⟨i,_,hmin⟩ :=
    Finset.exists_min_image Finset.univ hs (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
  obtain ⟨v,hi,hv,hV,hc',hr',_⟩ := seven_nearest_facet_projection b w hs ns i hw hp
    (fun j=>hmin j (Finset.mem_univ _)) hns hinj hcoord hr
  refine ⟨i,hs i,ns i,v ∘ i.succAbove,hp i,hns i,fun j=>hv _ (Fin.succAbove_ne _ _),?_,?_,?_,?_⟩
  · rw [Fin.sum_univ_succAbove _ i,hi,zero_add] at hV
    exact hV
  · rw [Fin.sum_univ_succAbove _ i,hi,zero_smul,zero_add] at hc'
    exact hc'
  · exact fun j=>hr' _ (Fin.succAbove_ne _ _)
  · have hh := (ha.comp_embedding i.succAboveEmb).vadd (v:= -(hs i • ns i))
    change AffineIndependent ℝ (fun j : Fin 7 => (-(hs i • ns i)) +ᵥ p (i.succAbove j)) at hh
    simpa only [vadd_eq_add,add_comm,←sub_eq_add_neg,Function.comp_def,Fin.coe_succAboveEmb] using hh

#print axioms seven_project_nearest_facet
end OSP.Borsuk
