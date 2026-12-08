import LeeNoelEffectiveBase
namespace OSP.LeeNoel
noncomputable section
open Set MeasureTheory
open scoped ENNReal

def complFinite {n : ℕ} (G : FiniteProfileGraph n) : FiniteProfileGraph n where
  adj i j := if i=j then false else !G.adj i j
  symmetry i j := by rw [G.symmetry i j]; simp [eq_comm]
  diagonal i := by simp

theorem finite_triangle_formula (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    tri (ofFinite m G) =
      (∑ z : GridTriple m, boolWeight (G.adj z.1 z.2.1)*boolWeight (G.adj z.2.1 z.2.2)*
        boolWeight (G.adj z.2.2 z.1))/(((m+1:ℕ):ℝ)^3) := by
  exact grid_expectation m (fun z => boolWeight (G.adj z.1 z.2.1)*boolWeight (G.adj z.2.1 z.2.2)*
        boolWeight (G.adj z.2.2 z.1))

theorem finite_blue_triangle_formula (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    tri (complement (ofFinite m G)) =
      (∑ z : GridTriple m, (1-boolWeight (G.adj z.1 z.2.1))*(1-boolWeight (G.adj z.2.1 z.2.2))*
        (1-boolWeight (G.adj z.2.2 z.1)))/(((m+1:ℕ):ℝ)^3) := by
  exact grid_expectation m (fun z => (1-boolWeight (G.adj z.1 z.2.1))*(1-boolWeight (G.adj z.2.1 z.2.2))*
        (1-boolWeight (G.adj z.2.2 z.1)))

theorem triangle_complFinite_error (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    |tri (complement (ofFinite m G)) - tri (ofFinite m (complFinite G))| ≤ 3/(m+1:ℕ) := by
  let w := fun i j => 1-boolWeight (G.adj i j)
  let f := fun z : GridTriple m => w z.1 z.2.1*w z.2.1 z.2.2*w z.2.2 z.1
  let g := fun z : GridTriple m => boolWeight ((complFinite G).adj z.1 z.2.1)*
    boolWeight ((complFinite G).adj z.2.1 z.2.2)*boolWeight ((complFinite G).adj z.2.2 z.1)
  let u := fun z : GridTriple m => (if z.1=z.2.1 then (1:ℝ) else 0) +
    (if z.2.1=z.2.2 then (1:ℝ) else 0) + (if z.2.2=z.1 then (1:ℝ) else 0)
  have hu (z : GridTriple m) : 0 ≤ f z-g z ∧ f z-g z ≤ u z := by
    rcases z with ⟨i,j,k⟩
    have hb (b : Bool) : 0 ≤ 1-boolWeight b ∧ 1-boolWeight b ≤ 1 := by
      cases b <;> norm_num [boolWeight]
    have hf0 : 0 ≤ f (i,j,k) := mul_nonneg (mul_nonneg (hb _).1 (hb _).1) (hb _).1
    have hf1 : f (i,j,k) ≤ 1 := mul_le_one₀ (mul_le_one₀ (hb _).2 (hb _).1 (hb _).2)
      (hb _).1 (hb _).2
    have hi (p q : Fin (m+1)) : 0 ≤ (if p=q then (1:ℝ) else 0) := by split <;> norm_num
    have hp (p q : Fin (m+1)) (h : p ≠ q) :
        boolWeight ((complFinite G).adj p q) = w p q := by
      unfold w
      rw [show (complFinite G).adj p q = !G.adj p q from if_neg h]
      cases G.adj p q <;> norm_num [boolWeight]
    by_cases e₁ : i=j
    · have hg : g (i,j,k) = 0 := by simp [g,e₁,(complFinite G).diagonal,boolWeight]
      have hu' : 1 ≤ u (i,j,k) := by simp only [u,e₁,if_true]; split <;> split <;> norm_num
      exact ⟨by simpa [hg] using hf0, by simpa [hg] using hf1.trans hu'⟩
    by_cases e₂ : j=k
    · have hg : g (i,j,k) = 0 := by simp [g,e₂,(complFinite G).diagonal,boolWeight]
      have hu' : 1 ≤ u (i,j,k) := by simp only [u,e₂,if_true]; split <;> split <;> norm_num
      exact ⟨by simpa [hg] using hf0, by simpa [hg] using hf1.trans hu'⟩
    by_cases e₃ : k=i
    · have hg : g (i,j,k) = 0 := by simp [g,e₃,(complFinite G).diagonal,boolWeight]
      have hu' : 1 ≤ u (i,j,k) := by simp only [u,e₃,if_true]; split <;> split <;> norm_num
      exact ⟨by simpa [hg] using hf0, by simpa [hg] using hf1.trans hu'⟩
    · have hfg : g (i,j,k) = f (i,j,k) := by simp only [g,f,hp i j e₁,hp j k e₂,hp k i e₃]
      rw [hfg,sub_self]
      exact ⟨le_refl _,by unfold u; positivity⟩
  have hs : (∑ z, u z) = 3*(((m+1:ℕ):ℝ)^2) := by
    simp only [u, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have hconst (i j : Fin (m+1)) :
        (∑ _k : Fin (m+1), if i=j then (1:ℝ) else 0) = if i=j then (m+1:ℕ) else 0 := by
      by_cases h : i=j <;> simp [h]
    simp_rw [hconst]
    simp [Finset.sum_ite_eq',Finset.sum_ite_eq]
    ring
  have hb := Finset.sum_nonneg (s := (Finset.univ : Finset (GridTriple m))) fun z _ => (hu z).1
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (GridTriple m))) fun z _ => (hu z).2
  rw [hs,Finset.sum_sub_distrib] at hh
  rw [Finset.sum_sub_distrib] at hb
  rw [finite_blue_triangle_formula,finite_triangle_formula]
  change |(∑ z, f z)/_-(∑ z, g z)/_| ≤ _
  rw [← sub_div,abs_of_nonneg (div_nonneg hb (by positivity))]
  have hn : (0:ℝ)<(m+1:ℕ) := by positivity
  calc
    _ ≤ (3*(((m+1:ℕ):ℝ)^2))/(((m+1:ℕ):ℝ)^3) := div_le_div_of_nonneg_right hh (by positivity)
    _ = 3/(m+1:ℕ) := by field_simp

#print axioms triangle_complFinite_error

noncomputable instance (n : ℕ) : Fintype (FiniteProfileGraph n) :=
  Fintype.ofInjective (fun G : FiniteProfileGraph n => G.adj) (by
    intro G H h
    cases G
    cases H
    cases h
    rfl)

/-- Lovász–Szegedy (2006), arXiv:math/0408173v2, Lemma 2.4(b,c),
    on the edge, the triangle, and the triangle in the complement of the
    same graphon sample. The complement of a W-random simple graph is
    a (1-W)-random simple graph. -/
def SampleMomentsInput : Prop :=
  ∀ (m : ℕ) (W : Graphon), ∃ μ : FiniteProfileGraph (m+1) → ℝ,
    (∀ G, 0 ≤ μ G) ∧ (∑ G, μ G) = 1 ∧
    ∀ (f : FiniteProfileGraph (m+1) → ℝ) (τ : ℝ),
      ((f = fun G => e (ofFinite m G)) ∧ τ = e W) ∨
      ((f = fun G => tri (ofFinite m G)) ∧ τ = tri W) ∨
      ((f = fun G => tri (ofFinite m (complFinite G))) ∧ τ = tri (complement W)) →
      |(∑ G, μ G*f G)-τ| ≤ 3/(m+1:ℕ) ∧
      (∑ G, μ G*(f G-(∑ H, μ H*f H))^2) ≤ 9/(m+1:ℕ)

theorem sample_exists (mom : SampleMomentsInput) (m : ℕ) (W : Graphon) {δ : ℝ} (hδ : 0 < δ)
    (hn : 54/(m+1:ℕ) < δ^2) :
    ∃ G : FiniteProfileGraph (m+1),
      |e (ofFinite m G)-e W| ≤ δ ∧
      |tri (ofFinite m G)-tri W| ≤ δ ∧
      |tri (ofFinite m (complFinite G))-tri (complement W)| ≤ δ := by
  classical
  obtain ⟨μ,hμ,hm,hMom⟩ := mom m W
  have hM : (0:ℝ)<(m+1:ℕ) := by positivity
  have hM1 : (1:ℝ)≤(m+1:ℕ) := by exact_mod_cast Nat.succ_pos m
  have hErr (f : FiniteProfileGraph (m+1) → ℝ) (τ : ℝ)
      (hb : |(∑ G, μ G*f G)-τ| ≤ 3/(m+1:ℕ))
      (hv : (∑ G, μ G*(f G-(∑ H, μ H*f H))^2) ≤ 9/(m+1:ℕ)) :
      (∑ G, μ G*(f G-τ)^2) ≤ 18/(m+1:ℕ) := by
    let mean := ∑ G, μ G*f G
    have mid : (∑ G, μ G*(f G-τ)^2) =
        (∑ G, μ G*(f G-mean)^2)+(mean-τ)^2 := by
      calc
        _ = ∑ G, (μ G*(f G-mean)^2 + 2*(mean-τ)*(μ G*f G - μ G*mean) + μ G*(mean-τ)^2) := by
          apply Finset.sum_congr rfl
          intro G _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hm, one_mul, ← show mean = (∑ G, μ G*f G) from rfl]
          ring
    have hbsq : (mean-τ)^2 ≤ (3/(m+1:ℕ):ℝ)^2 := by
      rw [← sq_abs (mean-τ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb _
    have hcap : (3/(m+1:ℕ):ℝ)^2 ≤ 9/(m+1:ℕ) := by
      have hdiv : (1:ℝ)/(m+1:ℕ) ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hM1)
      calc
        _ = (9/(m+1:ℕ):ℝ)*(1/(m+1:ℕ)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hdiv
    rw [mid]
    change (∑ G, μ G*(f G-mean)^2) ≤ 9/(m+1:ℕ) at hv
    calc
      _ ≤ (9:ℝ)/(m+1:ℕ)+(9:ℝ)/(m+1:ℕ) := add_le_add hv (hbsq.trans hcap)
      _ = _ := by ring
  let a := fun G => e (ofFinite m G)-e W
  let b := fun G => tri (ofFinite m G)-tri W
  let c := fun G => tri (ofFinite m (complFinite G))-tri (complement W)
  have eA := hMom (fun G => e (ofFinite m G)) (e W) (Or.inl ⟨rfl,rfl⟩)
  have eB := hMom (fun G => tri (ofFinite m G)) (tri W) (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have eC := hMom (fun G => tri (ofFinite m (complFinite G))) (tri (complement W)) (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have hEa : (∑ G, μ G*(a G)^2) ≤ 18/(m+1:ℕ) := hErr _ _ eA.1 eA.2
  have hEb : (∑ G, μ G*(b G)^2) ≤ 18/(m+1:ℕ) := hErr _ _ eB.1 eB.2
  have hEc : (∑ G, μ G*(c G)^2) ≤ 18/(m+1:ℕ) := hErr _ _ eC.1 eC.2
  by_contra! h
  have bad G : δ^2 ≤ (a G)^2+(b G)^2+(c G)^2 := by
    have hbad : δ < |a G| ∨ δ < |b G| ∨ δ < |c G| := by
      by_cases ha : |a G| ≤ δ
      · by_cases hb : |b G| ≤ δ
        · exact Or.inr (Or.inr (h G ha hb))
        · exact Or.inr (Or.inl (lt_of_not_ge hb))
      · exact Or.inl (lt_of_not_ge ha)
    have hs (x : ℝ) (hx : δ < |x|) : δ^2 ≤ x^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hδ.le hx.le _
    rcases hbad with ha|hb|hc
    · nlinarith only [hs _ ha,sq_nonneg (b G),sq_nonneg (c G)]
    · nlinarith only [hs _ hb,sq_nonneg (a G),sq_nonneg (c G)]
    · nlinarith only [hs _ hc,sq_nonneg (a G),sq_nonneg (b G)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun G _ => mul_le_mul_of_nonneg_left (bad G) (hμ G))
  simp only [← Finset.sum_mul,hm,one_mul,mul_add,Finset.sum_add_distrib] at ht
  apply (not_le_of_gt hn)
  calc
    _ ≤ _ := ht
    _ ≤ (18:ℝ)/(m+1:ℕ)+(18:ℝ)/(m+1:ℕ)+(18:ℝ)/(m+1:ℕ) := add_le_add (add_le_add hEa hEb) hEc
    _ = _ := by ring

#print axioms sample_exists


theorem sample_net (mom : SampleMomentsInput) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hn : 54/(m+1:ℕ) < (ε/16)^2) (hn' : 3/(m+1:ℕ) ≤ ε/16) :
    ∀ W : Graphon, ∃ G : FiniteProfileGraph (m+1),
      |(profile W).x-(profile (ofFinite m G)).x| ≤ ε ∧
      |A (profile W)-A (profile (ofFinite m G))| ≤ ε ∧
      |B (profile W)-B (profile (ofFinite m G))| ≤ ε := by
  intro W
  obtain ⟨G,ha,hb,hc⟩ := sample_exists mom m W (show 0 < ε/16 by positivity) hn
  refine ⟨G,?_,?_,?_⟩
  · change |2*e W-1-(2*e (ofFinite m G)-1)| ≤ ε
    rw [show 2*e W-1-(2*e (ofFinite m G)-1)=2*(e W-e (ofFinite m G)) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_sub_comm]
    linarith only [ha,hε]
  · change |8*tri W-8*tri (ofFinite m G)| ≤ ε
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8),abs_sub_comm]
    linarith only [hb,hε]
  · change |8*tri (complement W)-8*tri (complement (ofFinite m G))| ≤ ε
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8),abs_sub_comm]
    have hd := abs_sub_le (tri (complement (ofFinite m G))) (tri (ofFinite m (complFinite G))) (tri (complement W))
    linarith only [hd,hc,hn',(triangle_complFinite_error m G)]

#print axioms sample_net

end
end OSP.LeeNoel
