import PaleyMargins
set_option linter.unusedSectionVars false
open scoped Pointwise BigOperators
namespace OSP.Paley
section FiniteAdd
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem card_le_shiftAll_of_subset {S A B : Finset G} (h : A+B ⊆ S) :
    B.card ≤ (shiftAll S A).card := Finset.card_le_card (admissible_iff.mp h)

theorem shiftAll_anti {S A T : Finset G} (h : T ⊆ A) :
    shiftAll S A ⊆ shiftAll S T := by
  intro x hx
  exact mem_shiftAll.mpr (fun a ha => mem_shiftAll.mp hx a (h ha))

theorem add_subset_of_right_subset {A B T : Finset G} (h : B ⊆ T) :
    A+B ⊆ A+T := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨a,ha,b,h hb,rfl⟩

theorem card_add_max {S A B : Finset G} (h : A+B ⊆ S) :
    (A+B).card ≤ (A+shiftAll S A).card :=
  Finset.card_le_card (add_subset_of_right_subset (admissible_iff.mp h))

theorem two_translate_reduction {A B : Finset G} (hA : A.card = 2) :
    ∃ d : G, d ≠ 0 ∧ ∃ B' : Finset G, B'.card = B.card ∧ A+B = ({0,d} : Finset G)+B' := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hA
  refine ⟨b-a,sub_ne_zero.mpr (Ne.symm hab), translate a B, card_translate,?_⟩
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, translate_mem]
  constructor
  · rintro ⟨c,hc,e,he,rfl⟩
    rcases hc with hc | hc <;> subst c
    · exact ⟨0,Or.inl rfl,a+e,by simpa [add_comm] using he,zero_add _⟩
    · exact ⟨b-a,Or.inr rfl,a+e,by simpa [add_comm] using he,by abel⟩
  · rintro ⟨c,hc,e,he,rfl⟩
    rcases hc with hc | hc <;> subst c
    · exact ⟨a,Or.inl rfl,e-a,he,by abel⟩
    · exact ⟨b,Or.inr rfl,e-a,he,by abel⟩

theorem three_card_overlap {A : Finset G} (hA : A.card=3) :
    ∃ a ∈ A, ∃ b ∈ A,
      (shiftPair A a b).card ≤ 5 ∧
      ∀ S : Finset G, (A+shiftAll S A).card + (shiftAll S (shiftPair A a b)).card ≤
        3*(shiftAll S A).card := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hA
  have ha : a ∈ ({a,b,c} : Finset G) := by simp
  have hb : b ∈ ({a,b,c} : Finset G) := by simp
  refine ⟨a,ha,b,hb,?_,fun S => add_three_bound S⟩
  have hc := card_shiftPair ha hb
  omega

theorem pair_approx {S : Finset G} {p a E : ℝ} {d : G}
    (h₂ : ({0,d} : Finset G).card=2) (h₂' : ({0,-d} : Finset G).card=2)
    (h₃ : ({0,d,-d} : Finset G).card=3)
    (hE : ∀ T : Finset G, T.card ≤ 3 → |((shiftAll S T).card:ℝ)-p*a^T.card| ≤ E) :
    |((({0,d}:Finset G)+shiftAll S {0,d}).card:ℝ)-p*(2*a^2-a^3)| ≤ 3*E := by
  have h := two_max_card S d
  have hr : ((({0,d}:Finset G)+shiftAll S {0,d}).card:ℝ) + ((shiftAll S {0,d,-d}).card:ℝ)
      = ((shiftAll S {0,d}).card:ℝ)+((shiftAll S {0,-d}).card:ℝ) := by exact_mod_cast h
  have e₁ := abs_le.mp (hE {0,d} (by omega))
  have e₂ := abs_le.mp (hE {0,-d} (by omega))
  have e₃ := abs_le.mp (hE {0,d,-d} (by omega))
  rw [h₂] at e₁; rw [h₂'] at e₂; rw [h₃] at e₃
  apply abs_le.mpr
  constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]

theorem three_approx {S A : Finset G} {p a E : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hA : A.card=3)
    (hE : ∀ T : Finset G, T.card ≤ 5 → |((shiftAll S T).card:ℝ)-p*a^T.card| ≤ E) :
    ((A+shiftAll S A).card:ℝ) ≤ p*(3*a^3-a^5)+4*E := by
  obtain ⟨c,hc,d,hd,hcd,hO⟩ := three_card_overlap hA
  have h := hO S
  have hr : ((A+shiftAll S A).card:ℝ)+((shiftAll S (shiftPair A c d)).card:ℝ) ≤
      3*((shiftAll S A).card:ℝ) := by exact_mod_cast h
  have e₁ := (abs_le.mp (hE A (by omega))).2
  rw [hA] at e₁
  have e₂ := (abs_le.mp (hE (shiftPair A c d) hcd)).1
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' hcd) hp
  linarith

theorem four_plus_approx {S A : Finset G} {p a E : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hA : 4 ≤ A.card)
    (hE : ((shiftAll S A).card:ℝ) ≤ p*a^A.card + E) :
    ((A+shiftAll S A).card:ℝ) ≤ p*(4*a^4)+(A.card:ℝ)*E := by
  have hm := power_times_nat_antitone ha ha' (show 1 ≤ (4:ℕ) by decide) hA
  norm_num at hm
  calc
    _ ≤ (A.card:ℝ)*((shiftAll S A).card:ℝ) := by exact_mod_cast Finset.card_add_le
    _ ≤ (A.card:ℝ)*(p*a^A.card+E) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hm hp]

end FiniteAdd
#print axioms pair_approx
#print axioms three_approx
#print axioms four_plus_approx
end OSP.Paley
