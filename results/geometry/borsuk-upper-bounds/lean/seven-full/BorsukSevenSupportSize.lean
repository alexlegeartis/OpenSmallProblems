import BorsukSevenHighRadius
open scoped BigOperators
namespace OSP.Borsuk

/-- Above the small-radius cutoff, every positive affinely independent
Carathéodory representation of the center has seven or eight terms. -/
theorem seven_support_size {A : Set E7} {r : ℝ}
    (hr : 651/1000 < r) (hA : ∀ x∈A, ∀ y∈A, ‖x-y‖^2 ≤ 1)
    {I : Type} [Fintype I] (p : I → E7) (w : I → ℝ)
    (hp : ∀ i, p i∈A ∧ ‖p i‖=r) (ha : AffineIndependent ℝ p)
    (hw : ∀ i, 0<w i) (hW : ∑ i,w i=1) (hc : ∑ i,w i • p i=0) :
    (Fintype.card I=7 ∧ r^2≤3/7) ∨ (Fintype.card I=8 ∧ r^2≤7/16) := by
  classical
  have hi : Nonempty I := by
    by_contra! hn
    have hz : (∑ j,w j)=0 := Finset.sum_eq_zero fun j _ => (hn.false j).elim
    linarith only [hW,hz]
  letI := hi
  let m := Fintype.card I
  let σ : Fin m ≃ I := (Fintype.equivFin I).symm
  have hdim := ha.finrank_vectorSpan_add_one
  have hdimle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ 7 := by
    simpa [E7] using Submodule.finrank_le (vectorSpan ℝ (Set.range p))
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
  have hE (j : Fin m) : energy (z j)=r^2 := by
    rw [← (hp (σ j)).2, EuclideanSpace.real_norm_sq_eq]; rfl
  have hD (i j : Fin m) : sqDistance (z i) (z j)≤1 := by
    simpa [sqDistance,z,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply] using
      hA (p (σ i)) (hp _).1 (p (σ j)) (hp _).1
  have hJ := seven_contact_jung (fun j => (hw (σ j)).le) hV hZ hE hD
  change 2*r^2 ≤ 1-(∑ i,(v i)^2) at hJ
  have hQ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,hV,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hQ
  have he : 0≤∑ j,(v j)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hAUX (k : ℕ) (hk : m ≤ k) : 1 ≤ (k:ℝ)*(∑ j,(v j)^2) := by
    rw [mul_comm] at hQ
    apply hQ.trans
    have hh : (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right hh he
  have hm₇ : 7≤m := by
    by_contra! h
    have hneg := hAUX 6 (by omega)
    norm_num at hneg
    have hr' := (sq_le_sq₀ (by norm_num : (0:ℝ)≤651/1000) (by linarith)).2 hr.le
    nlinarith only [hJ,hneg,hr']
  by_cases h : m=7
  · left
    have h₇ := hAUX 7 h.le
    norm_num at h₇
    exact ⟨h,by nlinarith only [hJ,h₇]⟩
  · right
    have h₈ := hAUX 8 hm₈
    norm_num at h₈
    exact ⟨by change m=8; omega,by nlinarith only [hJ,h₈]⟩

#print axioms seven_support_size
end OSP.Borsuk
