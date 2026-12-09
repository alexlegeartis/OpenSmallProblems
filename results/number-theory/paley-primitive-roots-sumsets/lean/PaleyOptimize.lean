import PaleyZMod
set_option linter.unusedSectionVars false
open scoped Pointwise BigOperators
namespace OSP.Paley
section FiniteAdd
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def admissible (S A B : Finset G) : Prop := 2 ≤ A.card ∧ 2 ≤ B.card ∧ A+B ⊆ S

def optimal (S A B : Finset G) : Prop :=
  admissible S A B ∧ ∀ X Y : Finset G, admissible S X Y → (X+Y).card ≤ (A+B).card

theorem two_max_admissible {S : Finset G} {p a E : ℝ} {d : G}
    (hd : d ≠ 0) (hdd : d ≠ -d)
    (hE : ∀ T : Finset G, T.card ≤ 3 → |((shiftAll S T).card:ℝ)-p*a^T.card| ≤ E)
    (hsize : 1 < p*a^2-E) :
    admissible S {0,d} (shiftAll S {0,d}) := by
  have hh := (odd_pair_cards hd hdd).1
  have hL := (abs_le.mp (hE {0,d} (by omega))).1
  rw [hh] at hL
  have hc : 1 < ((shiftAll S {0,d}).card:ℝ) := by linarith
  exact ⟨hh.ge,by exact_mod_cast hc,admissible_iff.mpr subset_rfl⟩

theorem exists_optimal {S A B : Finset G} (h : admissible S A B) :
    ∃ X Y : Finset G, optimal S X Y := by
  classical
  let s : Finset (Finset G × Finset G) := Finset.univ.filter (fun P => admissible S P.1 P.2)
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image s (fun P => (P.1+P.2).card)
    (show s.Nonempty from ⟨(A,B), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  exact ⟨P.1,P.2,(Finset.mem_filter.mp hP).2,
    fun U V huv => hmax (U,V) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩)⟩

theorem optimal_two_error {S A B : Finset G} {p a E : ℝ}
    (h : optimal S A B) (hA : A.card=2)
    (hodd : ∀ d:G, d ≠ 0 → d ≠ -d)
    (hE : ∀ T : Finset G, T.card ≤ 3 → |((shiftAll S T).card:ℝ)-p*a^T.card| ≤ E)
    (hsize : 1 < p*a^2-E) :
    |((A+B).card:ℝ)-p*(2*a^2-a^3)| ≤ 3*E := by
  obtain ⟨d,hd,B',_,he⟩ := two_translate_reduction (B:=B) hA
  have hadm := two_max_admissible hd (hodd d hd) hE hsize
  have hs : ({0,d}:Finset G)+B' ⊆ S := he ▸ h.1.2.2
  have hu := card_add_max hs
  have hl := h.2 _ _ hadm
  rw [← he] at hu
  have hx := le_antisymm hu hl
  rw [hx]
  obtain ⟨h₂,h₂',h₃⟩ := odd_pair_cards hd (hodd d hd)
  exact pair_approx h₂ h₂' h₃ hE

theorem optimal_symm {S A B : Finset G} (h : optimal S A B) : optimal S B A := by
  refine ⟨⟨h.1.2.1,h.1.1,?_⟩,?_⟩
  · rw [add_comm]; exact h.1.2.2
  · rw [add_comm B A]; exact h.2
end FiniteAdd

def Budget (p : ℕ) [Fact p.Prime] (L R C : ℕ) (E₂ E H : ℝ) : Prop :=
  let a := primitiveDensity p
  5 ≤ L ∧ 0 ≤ E ∧ 0 ≤ H ∧ 1 < (p:ℝ)*a^2-E₂ ∧
  3*E₂ ≤ (p:ℝ)*a^2/64 ∧ (L:ℝ)*E ≤ (p:ℝ)*a^2/64 ∧
  (p:ℝ)*((L:ℝ)*(1/2)^L)+H*(R:ℝ)^2 ≤ (p:ℝ)*a^2 ∧
  (C:ℝ)*((p:ℝ)*(1/2)^R+H*R) ≤ (p:ℝ)*a^2

theorem finite_optimum (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {L R C : ℕ} {E₂ E H q : ℝ} (hq : q < 1)
    (bud : Budget p L R C E₂ E H)
    (h₂ : ∀ T : Finset (ZMod p), T.card ≤ 3 →
      |((shiftAll (primitives p) T).card:ℝ)-(p:ℝ)*(primitiveDensity p)^T.card| ≤ E₂)
    (hE : ∀ T : Finset (ZMod p), T.card ≤ L →
      |((shiftAll (primitives p) T).card:ℝ)-(p:ℝ)*(primitiveDensity p)^T.card| ≤ E)
    (hN : ∀ T : Finset (ZMod p), T.card ≤ R →
      ((shiftAll (nonresidues p) T).card:ℝ) ≤ (p:ℝ)*(1/2)^T.card+H*T.card)
    (paley : ∀ A B : Finset (ZMod p), C < A.card → C < B.card →
      |∑ a ∈ A, ∑ b ∈ B, (quadraticChar (ZMod p) (a+b):ℝ)| ≤ q*((A.card:ℝ)*(B.card:ℝ))) :
    (∃ A B, optimal (primitives p) A B) ∧
    ∀ A B, optimal (primitives p) A B →
      min A.card B.card = 2 ∧
      |((A+B).card:ℝ)-(p:ℝ)*(2*(primitiveDensity p)^2-(primitiveDensity p)^3)| ≤ 3*E₂ := by
  obtain ⟨hL,hE₀,hH,hsize,b₂,bE,bM,bC⟩ := bud
  have ha := primitiveDensity_pos_le p hp
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 : (1:ZMod p) ≠ 0 := one_ne_zero
  have hn := primitive_nonresidue p hp
  have hw := two_max_admissible h1 (odd_zmod_pair p hp h1) h₂ hsize
  refine ⟨exists_optimal hw,?_⟩
  have proveFirst (X Y : Finset (ZMod p)) (ho : optimal (primitives p) X Y)
      (hs : X.card ≤ Y.card) :
      X.card = 2 ∧
      |((X+Y).card:ℝ)-(p:ℝ)*(2*(primitiveDensity p)^2-(primitiveDensity p)^3)| ≤ 3*E₂ := by
    have hmi := paley_excludes
      (χ := fun z : ZMod p => (quadraticChar (ZMod p) z : ℝ))
      (fun x hx => by exact_mod_cast ((Finset.mem_filter.mp (hn hx)).2))
      ho.1.2.2 hq (by have := ho.1.1; omega) (by have := ho.1.2.1; omega) (paley X Y)
    rw [min_eq_left hs] at hmi
    have h2 : X.card=2 := by
      have hh := ho.1.1
      by_contra! he
      have hbetter := compare_to_pair hpp ha.1 ha.2 hn ho.1.2.2 hL (by omega) hmi h1
        (odd_zmod_pair p hp h1) h₂ hE hE₀ hH hN b₂ bE bM bC
      exact (not_le_of_gt hbetter) (by exact_mod_cast ho.2 _ _ hw)
    exact ⟨h2, optimal_two_error ho h2 (fun d => odd_zmod_pair p hp) h₂ hsize⟩
  intro A B h
  by_cases hs : A.card ≤ B.card
  · simpa [min_eq_left hs] using proveFirst A B h hs
  · have hsb : B.card ≤ A.card := by omega
    simpa [min_eq_right hsb, add_comm B A] using proveFirst B A (optimal_symm h) hsb

#print axioms finite_optimum
end OSP.Paley

namespace OSP.Paley
open scoped Pointwise BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def optimalWithin (S A B : Finset G) (C : ℕ) : Prop :=
  admissible S A B ∧ min A.card B.card ≤ C ∧
  ∀ X Y : Finset G, admissible S X Y → min X.card Y.card ≤ C → (X+Y).card ≤ (A+B).card

theorem finite_optimum_within (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {L R C : ℕ} {E₂ E H : ℝ} (hC : 2 ≤ C)
    (bud : Budget p L R C E₂ E H)
    (h₂ : ∀ T : Finset (ZMod p), T.card ≤ 3 →
      |((shiftAll (primitives p) T).card:ℝ)-(p:ℝ)*(primitiveDensity p)^T.card| ≤ E₂)
    (hE : ∀ T : Finset (ZMod p), T.card ≤ L →
      |((shiftAll (primitives p) T).card:ℝ)-(p:ℝ)*(primitiveDensity p)^T.card| ≤ E)
    (hN : ∀ T : Finset (ZMod p), T.card ≤ R →
      ((shiftAll (nonresidues p) T).card:ℝ) ≤ (p:ℝ)*(1/2)^T.card+H*T.card) :
    (∃ A B, optimalWithin (primitives p) A B C) ∧
    ∀ A B, optimalWithin (primitives p) A B C →
      min A.card B.card = 2 ∧
      |((A+B).card:ℝ)-(p:ℝ)*(2*(primitiveDensity p)^2-(primitiveDensity p)^3)| ≤ 3*E₂ := by
  classical
  obtain ⟨hL,hE₀,hH,hsize,b₂,bE,bM,bC⟩ := bud
  have ha := primitiveDensity_pos_le p hp
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 : (1:ZMod p) ≠ 0 := one_ne_zero
  have hn := primitive_nonresidue p hp
  have hc1 := (odd_pair_cards h1 (odd_zmod_pair p hp h1)).1
  have hw := two_max_admissible h1 (odd_zmod_pair p hp h1) h₂ hsize
  have hwC : min ({0,1}:Finset (ZMod p)).card (shiftAll (primitives p) {0,1}).card ≤ C :=
    (min_le_left _ _).trans (hc1.symm ▸ hC)
  let Pset : Finset (Finset (ZMod p) × Finset (ZMod p)) := Finset.univ.filter
     (fun P => admissible (primitives p) P.1 P.2 ∧ min P.1.card P.2.card ≤ C)
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image Pset (fun P => (P.1+P.2).card)
    (show Pset.Nonempty from ⟨({0,1},shiftAll (primitives p) {0,1}),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hwC⟩⟩)
  refine ⟨⟨P.1,P.2,(Finset.mem_filter.mp hP).2.1,(Finset.mem_filter.mp hP).2.2,
    fun U V huv hcd => hmax (U,V) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv,hcd⟩)⟩,?_⟩
  have proveFirst (X Y : Finset (ZMod p)) (ho : optimalWithin (primitives p) X Y C)
      (hs : X.card ≤ Y.card) :
      X.card = 2 ∧
      |((X+Y).card:ℝ)-(p:ℝ)*(2*(primitiveDensity p)^2-(primitiveDensity p)^3)| ≤ 3*E₂ := by
    have hmi := ho.2.1
    rw [min_eq_left hs] at hmi
    have h2 : X.card=2 := by
      have hh := ho.1.1
      by_contra! he
      have hbetter := compare_to_pair hpp ha.1 ha.2 hn ho.1.2.2 hL (by omega) hmi h1
        (odd_zmod_pair p hp h1) h₂ hE hE₀ hH hN b₂ bE bM bC
      exact (not_le_of_gt hbetter) (by exact_mod_cast ho.2.2 _ _ hw hwC)
    obtain ⟨d,hd,Y',_,he⟩ := two_translate_reduction (B:=Y) h2
    have hadm := two_max_admissible hd (odd_zmod_pair p hp hd) h₂ hsize
    have hadmC : min ({0,d}:Finset (ZMod p)).card (shiftAll (primitives p) {0,d}).card ≤ C :=
      (min_le_left _ _).trans ((odd_pair_cards hd (odd_zmod_pair p hp hd)).1.symm ▸ hC)
    have hd' : ({0,d}:Finset (ZMod p))+Y' ⊆ primitives p := he ▸ ho.1.2.2
    have hu := card_add_max hd'
    have hl := ho.2.2 _ _ hadm hadmC
    rw [← he] at hu
    refine ⟨h2,?_⟩
    rw [le_antisymm hu hl]
    obtain ⟨h₂₀,h₂₁,h₃⟩ := odd_pair_cards hd (odd_zmod_pair p hp hd)
    exact pair_approx h₂₀ h₂₁ h₃ h₂
  intro A B h
  by_cases hs : A.card ≤ B.card
  · simpa [min_eq_left hs] using proveFirst A B h hs
  · have hsb : B.card ≤ A.card := by omega
    have hh : optimalWithin (primitives p) B A C := by
      rcases h with ⟨⟨hA,hB,hs⟩,hC,hm⟩
      exact ⟨⟨hB,hA,by rwa [add_comm]⟩,by rwa [min_comm],by rwa [add_comm B A]⟩
    simpa [min_eq_right hsb, add_comm B A] using proveFirst B A hh hsb

#print axioms finite_optimum_within
end OSP.Paley
