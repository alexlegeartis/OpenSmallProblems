import BorsukSevenSupportSize
import BorsukSevenMiddleEuclidean
import BorsukSevenSeam
open Set Metric
open scoped BigOperators
namespace OSP.Borsuk

def BorsukSevenEightThinThick : Prop :=
    ∀ {A : Set E7} {r : ℝ} {p : Fin 8 → E7} {w : Fin 8 → ℝ},
      (∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1) →
      (∀ x∈A, ‖x‖^2≤r^2) →
      seamR < r → r < 6576/10000 →
      (∀ i, p i ∈ A ∧ ‖p i‖=r) →
      AffineIndependent ℝ p →
      (∀ i, 0<w i) → (∑ i,w i=1) → (∑ i,w i • p i=0) →
      StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44

theorem borsuk_seven_of_eight_thin_thick (hEight : BorsukSevenEightThinThick) :
    ∀ {A : Set E7}, (∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1) →
      StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  classical
  intro A hA
  by_cases hne : A.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have hne : A.Nonempty := ⟨a,ha⟩
    have ha' : A ⊆ closedBall a 1 := by
      intro x hx
      rw [mem_closedBall,dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hA x hx a ha)
    let K := closure A
    have hK : IsCompact K := (isBounded_closedBall.subset ha').isCompact_closure
    obtain ⟨c,r,hr,hball,_,hmin⟩ := exists_minimum_enclosing_ball_seven hK (hne.mono subset_closure)
    by_cases hlow : r≤seamR
    · let Y : Set (Fin 7 → ℝ) := (fun x : E7=> x.ofLp) '' A
      have hcoords (x y : E7) : sqDistance x.ofLp y.ofLp=‖x-y‖^2 := by
        simp [sqDistance,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
      have hY : Normalized Y := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [hcoords]
        exact hA x hx y hy
      have hby : ∀ y∈Y, sqDistance y c.ofLp≤seamR^2 := by
        rintro _ ⟨x,hx,rfl⟩
        rw [hcoords]
        have hx' := (hball x (subset_closure hx)).trans hlow
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [seamR])).2 (by simpa [dist_eq_norm,seamR] using hx')
      obtain ⟨j,hj,t,q,hq,hd⟩ := borsuk_seven_seam_enclosing_ball hY hby
      let f (x : A) : Y := ⟨x.1.ofLp,⟨x.1,x.2,rfl⟩⟩
      refine ⟨j,hj,t ∘ f,q,hq,?_⟩
      intro x y hh
      simpa [f,hcoords] using hd (f x) (f y) hh
    · by_cases hhigh : 6576/10000≤r
      · apply borsuk_seven_high_minimum_enclosing_radius hne hA
        intro d R hR
        obtain ⟨y,hy,hd⟩ := hmin d
        exact hhigh.trans (hd.trans (closure_minimal hR (isClosed_le
          (show Continuous (fun x : E7 => dist x d) by fun_prop) continuous_const) hy))
      · have hxK : ∀ x∈K, ∀ y∈K, ‖x-y‖^2 ≤ 1 := by
          intro x hx y hy
          have h₂ (z : E7) (hz : z∈A) : ‖z-y‖^2 ≤ 1 :=
            closure_minimal (hA z hz) (isClosed_le (show Continuous (fun w : E7 => ‖z-w‖^2) by fun_prop) continuous_const) hy
          exact closure_minimal h₂ (isClosed_le (show Continuous (fun w : E7 => ‖w-y‖^2) by fun_prop) continuous_const) hx
        let B := (fun x : E7 => x-c) '' K
        have hB : IsCompact B := hK.image (continuous_id.sub continuous_const)
        have hBball : ∀ x∈B, ‖x‖ ≤ r := by
          rintro _ ⟨y,hy,rfl⟩
          simpa [dist_eq_norm] using hball y hy
        have hBmin : ∀ d : E7, ∃ y∈B, r ≤ ‖y-d‖ := by
          intro d
          obtain ⟨y,hy,h⟩ := hmin (c+d)
          exact ⟨y-c,⟨y,hy,rfl⟩,by simpa [dist_eq_norm,sub_sub] using h⟩
        have hC := centered_enclosing_minimum_contact_hull hB ((by norm_num [seamR] : 0<seamR).trans (lt_of_not_ge hlow)) hBball hBmin
        have hD : ∀ x∈B, ∀ y∈B, ‖x-y‖^2≤1 := by
          rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
          simpa [sub_sub_sub_cancel_right] using hxK x hx y hy
        have hball2 (x : E7) (hx : x∈B) : ‖x‖^2≤r^2 :=
          (sq_le_sq₀ (norm_nonneg _) hr).2 (hBball x hx)
        obtain ⟨I,_,p,w,hp,ha,hw,hW,hc⟩ := eq_pos_convex_span_of_mem_convexHull hC
        have hpt (i : I) : p i∈B ∧ ‖p i‖=r := hp ⟨i,rfl⟩
        have hlow₀ : 651/1000 < r := (by norm_num [seamR] : (651/1000:ℝ)<seamR).trans (lt_of_not_ge hlow)
        have sz := seven_support_size hlow₀ hD p w hpt ha hw hW hc
        have hcover : StrictCover (fun x y : B => ‖x.1-y.1‖^2) 44 := by
          rcases sz with ⟨h7,hr7⟩|⟨h8,_⟩
          · let σ := (finCongr h7.symm).trans (Fintype.equivFin I).symm
            exact borsuk_seven_middle_seven_contacts hD hball2 hlow₀.le hr7
              (p:=p ∘ σ) (w:=w ∘ σ) (fun j=>(hpt _).1) (fun j=>(hpt _).2)
              (ha.comp_embedding σ.toEmbedding) (fun j=>(hw _).le)
              (by simpa [Function.comp_def,σ.sum_comp w] using hW)
              (by simpa [Function.comp_def,σ.sum_comp (fun j=>w j • p j)] using hc)
          · let σ := (finCongr h8.symm).trans (Fintype.equivFin I).symm
            exact hEight hD hball2 (lt_of_not_ge hlow) (lt_of_not_ge hhigh)
              (p:=p ∘ σ) (w:=w ∘ σ) (fun j=>hpt _)
              (ha.comp_embedding σ.toEmbedding) (fun j=>hw _)
              (by simpa [Function.comp_def,σ.sum_comp w] using hW)
              (by simpa [Function.comp_def,σ.sum_comp (fun j=>w j • p j)] using hc)
        obtain ⟨j,hj,t,q,hq,hd⟩ := hcover
        let f (x : A) : B := ⟨x.1-c,⟨x.1,subset_closure x.2,rfl⟩⟩
        refine ⟨j,hj,t ∘ f,q,hq,?_⟩
        intro x y hh
        simpa [f,sub_sub_sub_cancel_right] using hd (f x) (f y) hh
  · exact ⟨0,by omega,fun x => (hne ⟨x.1,x.2⟩).elim,0,by norm_num,
      fun x _ _=>(hne ⟨x.1,x.2⟩).elim⟩

#print axioms borsuk_seven_of_eight_thin_thick
end OSP.Borsuk
