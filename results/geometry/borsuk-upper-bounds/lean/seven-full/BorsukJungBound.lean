import BorsukJungCircumcenter
import BorsukJungContactGram

open Set Metric
open scoped BigOperators
namespace OSP.Borsuk
variable {n : ℕ}
local notation "G" => EuclideanSpace ℝ (Fin n)

theorem euclidean_centered_jung_bound {A : Set G} {r : ℝ}
    (hA : ∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1)
    (h0 : 0 ∈ convexHull ℝ {x∈A | ‖x‖=r}) :
    r^2 ≤ (n:ℝ)/(2*((n:ℝ)+1)) := by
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
  have hdimle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ n := by
    have ht := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    simpa using ht
  have hm₈ : m≤n+1 := by dsimp [m]; omega
  let z (j : Fin m) : Fin n → ℝ := fun k => p (σ j) k
  let v := w ∘ σ
  have hV : ∑ j,v j=1 := by simpa [v,σ.sum_comp w] using hW
  have hZ : ∀ k, ∑ j,v j*z j k=0 := by
    intro k
    have hc' : ∑ j,v j • p (σ j)=0 := by
      simpa [v,σ.sum_comp (fun j => w j • p j)] using hc
    have h := congrArg (fun x : G => x k) hc'
    simpa [z,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using h
  have hP (j : I) : p j∈A ∧ ‖p j‖=r := hp ⟨j,rfl⟩
  have hE (j : Fin m) : energy (z j)=r^2 := by
    rw [← (hP (σ j)).2, EuclideanSpace.real_norm_sq_eq]; rfl
  have hD (i j : Fin m) : sqDistance (z i) (z j)≤1 := by
    have h := hA (p (σ i)) (hP _).1 (p (σ j)) (hP _).1
    simpa [sqDistance,z,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply] using h
  have hJ := euclidean_contact_jung (fun j => (hw (σ j)).le) hV hZ hE hD
  change 2*r^2 ≤ 1-(∑ i,(v i)^2) at hJ
  have hQ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,hV,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hQ
  have he : 0≤∑ j,(v j)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hm : (m : ℝ)≤n+1 := by exact_mod_cast hm₈
  have hC := mul_le_mul_of_nonneg_left hm he
  have hF := mul_le_mul_of_nonneg_left hJ (show (0:ℝ)≤n+1 by positivity)
  have hn : (0:ℝ)< 2*((n:ℝ)+1) := by positivity
  apply (le_div_iff₀ hn).2
  linarith only [hF,hQ,hC]

theorem euclidean_jung_compact {A : Set G} (hc : IsCompact A) (hne : A.Nonempty)
    (hA : ∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1) :
    ∃ c : G, ∃ r : ℝ, 0≤r ∧ r^2≤(n:ℝ)/(2*((n:ℝ)+1)) ∧
      (∀ x∈A, ‖x-c‖≤r) ∧ ∃ q∈A, ‖q-c‖=r := by
  obtain ⟨c,r,hr,hball,hmax,hmin⟩ := exists_minimum_enclosing_ball_euclidean hc hne
  have hb (x : G) (hx : x∈A) : ‖x-c‖≤r := by simpa only [dist_eq_norm] using hball x hx
  refine ⟨c,r,hr,?_,hb,by simpa only [dist_eq_norm] using hmax⟩
  rcases hr.eq_or_lt with h0|h0
  · rw [←h0,zero_pow (by decide)]; positivity
  · let B := (fun x : G => x-c) '' A
    have hBC : IsCompact B := hc.image (continuous_id.sub continuous_const)
    have hBB : ∀ x∈B, ‖x‖≤r := by
      rintro _ ⟨y,hy,rfl⟩
      exact hb y hy
    have hBM : ∀ d : G, ∃ y∈B, r≤‖y-d‖ := by
      intro d
      obtain ⟨y,hy,hd⟩ := hmin (c+d)
      refine ⟨y-c,⟨y,hy,rfl⟩,?_⟩
      simpa only [dist_eq_norm,sub_sub] using hd
    have hBD : ∀ x∈B, ∀ y∈B, ‖x-y‖^2≤1 := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      simpa only [sub_sub_sub_cancel_right] using hA x hx y hy
    exact euclidean_centered_jung_bound hBD (centered_enclosing_euclidean_contact_hull hBC h0 hBB hBM)

#print axioms euclidean_jung_compact
#print axioms euclidean_centered_jung_bound
end OSP.Borsuk
