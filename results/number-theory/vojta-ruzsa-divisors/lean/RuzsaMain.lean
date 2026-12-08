import RuzsaDivisorGrid
import RuzsaPolynomial
namespace OSP.Ruzsa
open scoped BigOperators

/-- Rational-points specialization of Vojta, Conjecture 2.3 (1998):
on (P¹)^m with the sum of coordinate 0, 1 and infinity divisors, the
truncated counting function charges each common prime of the tuple once.
We state only the chart uᵢ/vᵢ > 1, where max(uᵢ,vᵢ)=uᵢ.
The affine part of the proper exceptional set is enclosed by F=0. -/
def RationalProductVojta : Prop :=
  ∀ m : ℕ, 0<m → ∀ d : ℝ, 0<d →
    ∃ C : ℝ, ∃ F : MvPolynomial (Fin m) ℚ, F≠0 ∧
      ∀ u v : Fin m→ℕ, (∀ i,0<v i) → (∀ i,v i<u i) →
        (∀ i,Nat.Coprime (u i) (v i)) →
        MvPolynomial.eval (fun i=>(u i:ℚ)/(v i:ℚ)) F≠0 →
          (1-d)*(∑ i, Real.log (u i)) ≤ Real.log (rad (tupleProduct u v))+C

theorem large_ratio_grid_vanishes {m n : ℕ} {x e C : ℝ} (hn : 0<n) (he : 0<e)
    (F : MvPolynomial (Fin m) ℚ)
    (hC : ∀ u v : Fin m→ℕ, (∀ i,0<v i) → (∀ i,v i<u i) →
        (∀ i,Nat.Coprime (u i) (v i)) →
        MvPolynomial.eval (fun i=>(u i:ℚ)/(v i:ℚ)) F≠0 →
          (1-e/2)*(∑ i, Real.log (u i)) ≤ Real.log (rad (tupleProduct u v))+C)
    (hlarge : C<((m:ℝ)*e/2-1)*Real.log n) {a : ℕ}
    (ha : a∈intervalDivisors n x e) (hmin : ∀ b∈intervalDivisors n x e, a≤b)
    (z : Fin m→ℚ) (hz : ∀ i,z i∈ratios (intervalDivisors n x e) a) :
    MvPolynomial.eval z F=0 := by
  classical
  choose u v hv huv hc huD hvD hquot hclose using fun i => ratio_entry hn ha hmin (z i) (hz i)
  by_contra hz₀
  have hfun : (fun i=>(u i:ℚ)/(v i:ℚ))=z := funext hquot
  have hne : MvPolynomial.eval (fun i=>(u i:ℚ)/(v i:ℚ)) F≠0 := by rwa [hfun]
  exact height_contradiction hn u v hv huv huD hvD e C he hclose hlarge (hC u v hv huv hc hne)

theorem vojta_implies_ruzsa_all_centers (hV : RationalProductVojta)
    (e : ℝ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, 0<n → ∀ x : ℝ, 0<x →
      (intervalDivisors n x e).card ≤ B := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (2/e)
  have hm₀ : 0<m := by
    have hh : (0:ℝ)<m := (div_pos (by norm_num : (0:ℝ)<2) he).trans hm
    exact_mod_cast hh
  have hα : 0<(m:ℝ)*e/2-1 := by
    have hh := (div_lt_iff₀ he).mp hm
    linarith
  obtain ⟨C,F,hF,hC⟩ := hV m hm₀ (e/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_log_threshold ((m:ℝ)*e/2-1) C hα
  refine ⟨max N (F.totalDegree+1),fun n hn x hx=>?_⟩
  by_cases hs : n≤N
  · exact (interval_small n x e hn).trans (hs.trans (le_max_left _ _))
  have hbig := hN n (lt_of_not_ge hs)
  let A := intervalDivisors n x e
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    have ha : a∈A := A.min'_mem hA
    have hmin : ∀ b∈A, a≤b := fun b hb=>A.min'_le b hb
    have hap : 0<a := Nat.pos_of_dvd_of_pos ((interval_mem n x e a).1 ha).1 hn
    have hT : (ratios A a).card ≤ F.totalDegree :=
      grid_card_le F hF _ (large_ratio_grid_vanishes hn he F hC hbig ha hmin)
    have hh := ratios_card A a ha hap
    change A.card ≤ _
    rw [←hh]
    exact (Nat.add_le_add_right hT 1).trans (le_max_right _ _)
  · have hh : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change A.card ≤ _
    simp [hh]

theorem vojta_implies_ruzsa_near_square (hV : RationalProductVojta)
    (e : ℝ) (he : 0<e) :
    ∃ B : ℕ, ∀ n : ℕ, 0<n → (intervalDivisors n (Real.sqrt n) e).card ≤ B := by
  obtain ⟨B,hB⟩ := vojta_implies_ruzsa_all_centers hV e he
  exact ⟨B,fun n hn => hB n hn _ (Real.sqrt_pos.2 (by exact_mod_cast hn))⟩

#print axioms vojta_implies_ruzsa_all_centers
#print axioms vojta_implies_ruzsa_near_square
end OSP.Ruzsa
