import BorsukEightHighEuclidean
import Mathlib.Analysis.Convex.Caratheodory

open scoped BigOperators
namespace OSP.Borsuk

theorem borsuk_seven_high_of_centered_contact_hull {A : Set E7} {r : ℝ}
    (hA : ∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1) (hball : ∀ x∈A, ‖x‖^2≤r^2)
    (hr : 6576/10000≤r)
    (h0 : 0 ∈ convexHull ℝ {x∈A | ‖x‖=r}) :
    StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  classical
  obtain ⟨I, _, p, w, hp, ha, hw, hW, hc⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hi : Nonempty I := by
    by_contra! hn
    have h' : (∑ j,w j)=0 := Finset.sum_eq_zero fun j _ => (hn.false j).elim
    linarith only [hW,h']
  letI := hi
  let m := Fintype.card I
  let σ : Fin m ≃ I := (Fintype.equivFin I).symm
  have hdim := ha.finrank_vectorSpan_add_one
  have hdimle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ 7 := by
    have ht := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    simpa [E7] using ht
  have hm₈ : m≤8 := by dsimp [m]; omega
  let z (j : Fin m) : Fin 7 → ℝ := fun k => p (σ j) k
  let v := w ∘ σ
  have hV : ∑ j,v j=1 := by simpa [v,σ.sum_comp w] using hW
  have hZ : ∀ k, ∑ j,v j*z j k=0 := by
    intro k
    have hc' : ∑ j,v j • p (σ j)=0 := by
      simpa [v,σ.sum_comp (fun j => w j • p j)] using hc
    have h := congrArg (fun x : E7 => x k) hc'
    simpa [z,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using h
  have hP (j : I) : p j∈A ∧ ‖p j‖=r := hp ⟨j,rfl⟩
  have hE (j : Fin m) : energy (z j)=r^2 := by
    rw [← (hP (σ j)).2, EuclideanSpace.real_norm_sq_eq]; rfl
  have hD (i j : Fin m) : sqDistance (z i) (z j)≤1 := by
    have h := hA (p (σ i)) (hP _).1 (p (σ j)) (hP _).1
    simpa [sqDistance,z,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply] using h
  have hJ := seven_contact_jung (fun j => (hw (σ j)).le) hV hZ hE hD
  change 2*r^2 ≤ 1-(∑ i,(v i)^2) at hJ
  have hQ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,hV,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hQ
  have he : 0≤∑ j,(v j)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hm : (m : ℝ)≤8 := by exact_mod_cast hm₈
  have hC := mul_le_mul_of_nonneg_left hm he
  have hRR : r^2≤7/16 := by nlinarith only [hJ,hQ,hC]
  have hm₀ : 8≤m := by
    by_contra! h
    have h' : (m:ℝ)≤7 := by exact_mod_cast (show m≤7 by omega)
    have hC := mul_le_mul_of_nonneg_left h' he
    have hr' := (sq_le_sq₀ (by norm_num : (0:ℝ)≤6576/10000) (by linarith)).2 hr
    nlinarith only [hJ,hQ,hC,hr']
  have h8 : m=8 := le_antisymm hm₈ hm₀
  let τ : Fin 8 ≃ I := (finCongr h8.symm).trans σ
  exact borsuk_seven_high_eight_contacts hA hball hr hRR
    (p:=p ∘ τ) (w:=w ∘ τ)
    (fun j => (hP (τ j)).1) (fun j => (hP (τ j)).2)
    (ha.comp_embedding τ.toEmbedding) (fun j => hw (τ j))
    (by simpa [Function.comp_def,τ.sum_comp w] using hW)
    (by simpa [Function.comp_def,τ.sum_comp (fun j=>w j • p j)] using hc)

#print axioms borsuk_seven_high_of_centered_contact_hull
end OSP.Borsuk
