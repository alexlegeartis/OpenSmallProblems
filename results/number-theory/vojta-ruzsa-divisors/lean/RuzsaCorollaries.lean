import RuzsaMain
namespace OSP.Ruzsa

noncomputable def nearSquareDivisors (n : ℕ) (e : ℝ) : Finset ℕ := by
  classical
  exact n.divisors.filter (fun d : ℕ => Real.sqrt (n:ℝ)≤d ∧
    (d:ℝ)≤Real.sqrt (n:ℝ)+(n:ℝ)^((1:ℝ)/2-e))

theorem nearSquare_endpoint_eq (n : ℕ) (hn : 0<n) (e : ℝ) :
    intervalDivisors n (Real.sqrt (n:ℝ)) e=nearSquareDivisors n e := by
  have he : Real.sqrt (n:ℝ)*(1+(n:ℝ)^(-e)) =
      Real.sqrt (n:ℝ)+(n:ℝ)^((1:ℝ)/2-e) := by
    rw [mul_add,mul_one]
    congr 1
    rw [Real.sqrt_eq_rpow,sub_eq_add_neg,Real.rpow_add (show 0<(n:ℝ) by exact_mod_cast hn)]
  unfold intervalDivisors nearSquareDivisors
  simp only [he]

theorem vojta_implies_erdos_886 (hV : RationalProductVojta) (e : ℝ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, 0<n → (nearSquareDivisors n e).card ≤ B := by
  obtain ⟨B,hB⟩ := vojta_implies_ruzsa_near_square hV e he
  exact ⟨B,fun n hn=>nearSquare_endpoint_eq n hn e ▸ hB n hn⟩

theorem vojta_implies_letendre_uniform (hV : RationalProductVojta) (e : ℝ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, 0<n → ∀ θ : ℝ, (intervalDivisors n ((n:ℝ)^θ) e).card ≤ B := by
  obtain ⟨B,hB⟩ := vojta_implies_ruzsa_all_centers hV e he
  exact ⟨B,fun n hn θ => hB n hn _ (Real.rpow_pos_of_pos (by exact_mod_cast hn) θ)⟩

#print axioms vojta_implies_erdos_886
#print axioms vojta_implies_letendre_uniform
end OSP.Ruzsa
