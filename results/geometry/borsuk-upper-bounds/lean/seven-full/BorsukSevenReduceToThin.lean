import BorsukSevenThickBranch
import BorsukSevenSmallWeightCover
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThickCertificate

theorem seven_reduce_to_thin {A : Set E7} {r : ℝ} {p : Fin 8 → E7} {w : Fin 8 → ℝ}
    (hdiam : ∀ x∈A, ∀ z∈A, ‖x-z‖^2≤1) (hball : ∀ x∈A, ‖x‖^2≤r^2)
    (hlow : seamR<r) (hhigh : r<6576/10000)
    (hcontact : ∀ j,p j∈A ∧ ‖p j‖=r) (ha : AffineIndependent ℝ p)
    (hw : ∀ j,0<w j) (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hThin : ∀ (p' : AffineBasis (Fin 8) ℝ E7) (w' : Fin 8 → ℝ)
      (σ : Fin 8 ≃ Fin 8), (∀ j,p' j=p (σ j)) → (∀ j,w' j=w (σ j)) → (∀ j,w' j≤w' 0) →
      ∀ (i : Fin 14), (rowRLo i:ℝ)≤r → r≤rowRHi i →
        ∀ (h : Fin 8 → ℝ) (n : Fin 8 → E7),
        (∀ j,0<h j) → (∀ j,‖n j‖=1) → Function.Injective n →
        (∀ j x,p'.coord j x=w' j*(1-⟪n j,x⟫/h j)) →
        (∃ j,h j<(rowH i:ℝ)) → (p0 i:ℝ)≤w' 0 →
        StrictCover (fun x z : A => ‖x.1-z.1‖^2) 44) :
    StrictCover (fun x z : A => ‖x.1-z.1‖^2) 44 := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ w
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
  let σ := Equiv.swap (0:Fin 8) k
  let p' : Fin 8 → E7 := p ∘ σ
  let w' : Fin 8 → ℝ := w ∘ σ
  have ha' : AffineIndependent ℝ p' := ha.comp_embedding σ.toEmbedding
  have ht : affineSpan ℝ (Set.range p')=⊤ := by
    apply (ha'.affineSpan_eq_top_iff_card_eq_finrank_add_one).2
    simp [E7]
  let b : AffineBasis (Fin 8) ℝ E7 := ⟨p',ha',ht⟩
  have hw' (j : Fin 8) : 0<w' j := hw _
  have hm (j : Fin 8) : w' j≤w' 0 := by simpa [w',σ] using hk (σ j) (Finset.mem_univ _)
  have hW' : ∑ j,w' j=1 := by
    change ∑ j,w (σ j)=1
    rw [Equiv.sum_comp σ w]
    exact hW
  have hc' : ∑ j,w' j • b j=0 := by
    change ∑ j, (fun k=>w k • p k) (σ j)=0
    rw [Equiv.sum_comp σ (fun k=>w k • p k)]
    exact hc
  have hrp : 0≤r := by linarith only [show (0:ℝ)≤seamR by norm_num [seamR],hlow]
  have hbl (x : A) : ‖x.1‖≤r := (sq_le_sq₀ (norm_nonneg _) hrp).mp (hball _ x.2)
  have hct (j : Fin 8) : b j∈A ∧ ‖b j‖=r := hcontact _
  have hdis (x : A) (j : Fin 8) : ‖x.1-b j‖≤1 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa using hdiam _ x.2 _ (hct j).1)
  obtain ⟨i,hri,hRi⟩ := select_radius_band (by simpa [seamR] using hlow.le) hhigh.le
  obtain ⟨h,n,hh,hn,hinj,hrep⟩ := seven_facet_normals b w' hw' hW' hc'
  by_cases hP : (p0 i:ℝ)≤w' 0
  · by_cases hH : ∀ j,(rowH i:ℝ)≤h j
    · exact seven_thick_band (fun x : A=>x.1) b w' h n hri hRi hw' hm hW' hc' hP (fun j=>(hct j).2)
        hn hH hrep (fun j=>hdiam _ (hct 0).1 _ (hct j).1) hbl hdis
    · push_neg at hH
      exact hThin b w' σ (fun _=>rfl) (fun _=>rfl) hm i hri hRi h n hh hn hinj hrep hH hP
  · exact seven_small_weight_cover (fun x : A=>x.1) b w' hri hRi hw' hm (lt_of_not_ge hP) hW' hc'
      (fun j=>(hct j).2) (fun j k=>hdiam _ (hct j).1 _ (hct k).1) hbl
      (fun x j=>hdiam _ x.2 _ (hct j).1)

#print axioms seven_reduce_to_thin
end OSP.Borsuk.ThickCertificate
