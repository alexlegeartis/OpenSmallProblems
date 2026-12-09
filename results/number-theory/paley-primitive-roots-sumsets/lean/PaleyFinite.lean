import PaleyCore
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Pointwise BigOperators
namespace OSP.Paley
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem odd_pair_cards {d : G} (h : d ≠ 0) (hneg : d ≠ -d) :
    ({0,d} : Finset G).card=2 ∧ ({0,-d} : Finset G).card=2 ∧
    ({0,d,-d} : Finset G).card=3 := by
  have hn : -d ≠ 0 := by simpa using h
  rw [Finset.card_insert_of_notMem (by simp [h, Ne.symm h] : (0:G) ∉ ({d}:Finset G)),
    Finset.card_insert_of_notMem (by simp [hn,Ne.symm hn] : (0:G) ∉ ({-d}:Finset G)),
    Finset.card_insert_of_notMem (by simp [h,hn,Ne.symm h,Ne.symm hn] : (0:G) ∉ ({d,-d}:Finset G)),
    Finset.card_insert_of_notMem (by simp [hneg] : d ∉ ({-d}:Finset G))]
  simp

theorem medium_card_bound {S N A B : Finset G} {p H : ℝ} {L R : ℕ}
    (hS : S ⊆ N) (hAB : A+B ⊆ S) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hL : 1 ≤ L) (hm : L ≤ A.card) (hR : A.card ≤ R)
    (hN : ∀ T : Finset G, T.card ≤ R →
      ((shiftAll N T).card:ℝ) ≤ p*(1/2)^T.card+H*T.card) :
    ((A+B).card:ℝ) ≤ p*((L:ℝ)*(1/2)^L)+H*(R:ℝ)^2 := by
  have hb := (card_le_shiftAll_of_subset (hAB.trans hS))
  have hc : ((A+B).card:ℝ) ≤ (A.card:ℝ)*B.card := by exact_mod_cast Finset.card_add_le
  have hB : (B.card:ℝ) ≤ p*(1/2)^A.card+H*A.card :=
    (show (B.card:ℝ) ≤ (shiftAll N A).card by exact_mod_cast hb).trans (hN A hR)
  have hM := power_times_nat_antitone (by norm_num : 0 ≤ (1/2:ℝ)) (le_refl _) hL hm
  have hpow : (A.card:ℝ)^2 ≤ (R:ℝ)^2 := by
    gcongr
  have h₁ := mul_le_mul_of_nonneg_left hB (show 0 ≤ (A.card:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hM hp
  have h₃ := mul_le_mul_of_nonneg_left hpow hH
  linarith only [hc,h₁,h₂,h₃]

theorem large_card_bound {S N A B : Finset G} {p H : ℝ} {R C : ℕ}
    (hS : S ⊆ N) (hAB : A+B ⊆ S) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hR : R ≤ A.card) (hC : A.card ≤ C)
    (hN : ∀ T : Finset G, T.card ≤ R →
      ((shiftAll N T).card:ℝ) ≤ p*(1/2)^T.card+H*T.card) :
    ((A+B).card:ℝ) ≤ (C:ℝ)*(p*(1/2)^R+H*R) := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hR
  have hb := (card_le_shiftAll_of_subset (hAB.trans hS)).trans (Finset.card_le_card (shiftAll_anti hT))
  have hN' := hN T hcard.le
  rw [hcard] at hN'
  have hB : (B.card:ℝ) ≤ p*(1/2)^R+H*R := (by exact_mod_cast hb : (B.card:ℝ) ≤ (shiftAll N T).card).trans hN'
  have hc : ((A+B).card:ℝ) ≤ (A.card:ℝ)*B.card := by exact_mod_cast Finset.card_add_le
  exact (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

theorem compare_to_pair {S N A B : Finset G} {p a E₂ E H : ℝ} {L R C : ℕ} {d : G}
    (hp : 0 < p) (ha : 0 < a) (ham : a ≤ 1/2)
    (hS : S ⊆ N) (hAB : A+B ⊆ S) (hL : 5 ≤ L) (hA : 3 ≤ A.card) (hAC : A.card ≤ C)
    (hd : d ≠ 0) (hdd : d ≠ -d)
    (h₂ : ∀ T : Finset G, T.card ≤ 3 → |((shiftAll S T).card:ℝ)-p*a^T.card| ≤ E₂)
    (hE : ∀ T : Finset G, T.card ≤ L → |((shiftAll S T).card:ℝ)-p*a^T.card| ≤ E)
    (hE₀ : 0 ≤ E) (hH : 0 ≤ H)
    (hN : ∀ T : Finset G, T.card ≤ R →
      ((shiftAll N T).card:ℝ) ≤ p*(1/2)^T.card+H*T.card)
    (budget₂ : 3*E₂ ≤ p*a^2/64) (budgetE : (L:ℝ)*E ≤ p*a^2/64)
    (budgetM : p*((L:ℝ)*(1/2)^L)+H*(R:ℝ)^2 ≤ p*a^2)
    (budgetC : (C:ℝ)*(p*(1/2)^R+H*R) ≤ p*a^2) :
    ((A+B).card:ℝ) < ((({0,d}:Finset G)+shiftAll S {0,d}).card:ℝ) := by
  have hcard := odd_pair_cards hd hdd
  have he := (abs_le.mp (pair_approx hcard.1 hcard.2.1 hcard.2.2 h₂)).1
  have hmass : 0 < p*a^2 := by positivity
  have hlo : (3/2:ℝ)*(p*a^2) ≤ p*(2*a^2-a^3) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ham) (show 0 ≤ p*a^2 by positivity)]
  by_cases hsmall : A.card < L
  · have hb : ((A+B).card:ℝ) ≤ (A+shiftAll S A).card := by exact_mod_cast card_add_max hAB
    by_cases hthree : A.card=3
    · have et := three_approx hp.le ha.le (by linarith) hthree (fun T ht => hE T (ht.trans hL))
      have hmar := mul_le_mul_of_nonneg_left (three_risk_margin ha.le ham) hp.le
      have hE₄ : 4*E ≤ (L:ℝ)*E := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ L by omega)) hE₀
      nlinarith only [hb,et,hmar,hE₄,budgetE,budget₂,he,hmass]
    · have hfour : 4 ≤ A.card := by omega
      have hmar := mul_le_mul_of_nonneg_left (four_risk_margin ha.le ham) hp.le
      have hE₄ : (A.card:ℝ)*E ≤ (L:ℝ)*E :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall.le) hE₀
      have eb : ((shiftAll S A).card:ℝ) ≤ p*a^A.card+E := by linarith [(abs_le.mp (hE A hsmall.le)).2]
      have et' := four_plus_approx hp.le ha.le ham hfour eb
      nlinarith only [hb,et',hmar,hE₄,budgetE,budget₂,he,hmass]
  · have hm : L ≤ A.card := by omega
    by_cases hr : A.card ≤ R
    · have hh := (medium_card_bound hS hAB hp.le hH (by omega) hm hr hN).trans budgetM
      linarith only [hh,he,budget₂,hlo,hmass]
    · have hh := (large_card_bound hS hAB hp.le hH (by omega) hAC hN).trans budgetC
      linarith only [hh,he,budget₂,hlo,hmass]

#print axioms compare_to_pair
end OSP.Paley
