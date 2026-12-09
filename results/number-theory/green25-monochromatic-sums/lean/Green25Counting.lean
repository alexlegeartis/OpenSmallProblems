import Green25Join
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open scoped BigOperators
namespace OSP.Green25

theorem lifted_mod_card {M : ℕ} (A R : Finset ℕ)
    (h : ∀ a ∈ A, a < M*2 ∧ a % M ∈ R) :
    A.card ≤ 2 * R.card := by
  let f (a : ℕ) := (a / M, a % M)
  have hf : Set.MapsTo f (A : Set ℕ) ((Finset.range 2 ×ˢ R : Finset (ℕ × ℕ)) : Set _) := by
    intro a ha
    have hx := h a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hx.1), hx.2⟩
  have hi : (A : Set ℕ).InjOn f := by
    intro a ha b hb hab
    have h1 : a / M = b / M := congrArg Prod.fst hab
    have h2 : a % M = b % M := congrArg Prod.snd hab
    have h3 := Nat.mod_add_div a M
    have h4 := Nat.mod_add_div b M
    rw [h1,h2] at h3
    exact h3.symm.trans h4
  simpa only [Finset.card_product, Finset.card_range] using Finset.card_le_card_of_injOn f hf hi

theorem rare_translate_card {L : Type*} (J : Finset ℕ) (K : Finset L)
    (R : L → Finset ℕ) (M b : ℕ) (hb : ∀ k ∈ K, (R k).card ≤ b) :
    (J.biUnion fun z => K.biUnion fun k => (R k).image fun r => (2*r+2*z) % M).card
      ≤ J.card * K.card * b := by
  calc
    _ ≤ ∑ z ∈ J, (K.biUnion fun k => (R k).image fun r => (2*r+2*z) % M).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ J, K.card * b := by
      apply Finset.sum_le_sum
      intro z hz
      calc
        _ ≤ ∑ k ∈ K, ((R k).image fun r => (2*r+2*z) % M).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ K, b := Finset.sum_le_sum (fun k hk => Finset.card_image_le.trans (hb k hk))
        _ = _ := by simp
    _ = _ := by simp [Nat.mul_assoc]

/-- A graph with all neighbor sets smaller than k admits a k-coloring. -/
theorem greedy_palette {V : Type*} [Fintype V] (adj : V → V → Prop)
    [DecidableRel adj] (K : ℕ)
    (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a, ¬adj a a)
    (hdeg : ∀ x, (Finset.univ.filter fun y => adj x y).card < K) :
    ∃ c : V → ℕ, (∀ x, c x < K) ∧ ∀ x y, adj x y → c x ≠ c y := by
  classical
  have ext (S : Finset V) :
      ∃ c : V → ℕ, (∀ x ∈ S, c x < K) ∧ ∀ x ∈ S, ∀ y ∈ S, adj x y → c x ≠ c y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c,hpal,hproper⟩ := ih
      let F := (S.filter fun y => adj a y).image c
      have hn : F.card < K := Finset.card_image_le.trans_lt
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans_lt (hdeg a))
      have hk : ∃ z ∈ Finset.range K, z ∉ F := by
        by_contra h
        have hsub : Finset.range K ⊆ F := by
          intro z hz
          by_contra hh
          exact h ⟨z,hz,hh⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        omega
      obtain ⟨z,hz,hzF⟩ := hk
      let c' (x : V) := if x = a then z else c x
      have hc' (x : V) (hx : x ∈ S) : c' x = c x := by
        have hn : x ≠ a := fun h => ha (h ▸ hx)
        simp [c',hn]
      refine ⟨c', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa [c'] using Finset.mem_range.mp hz
        · rw [hc' x hx]
          exact hpal x hx
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa | hx
        · subst x
          rcases Finset.mem_insert.mp hy with hya | hy
          · subst y
            exact (hirr a hxy).elim
          · rw [hc' y hy]
            change (if a = a then z else c a) ≠ c y
            rw [if_pos rfl]
            intro hh
            exact hzF (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hxy⟩,hh.symm⟩)
        · rcases Finset.mem_insert.mp hy with hya | hy
          · subst y
            rw [hc' x hx]
            change c x ≠ (if a = a then z else c a)
            rw [if_pos rfl]
            intro hh
            exact hzF (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hsym x a hxy⟩,hh⟩)
          · rw [hc' x hx,hc' y hy]
            exact hproper x hx y hy hxy
  obtain ⟨c,h1,h2⟩ := ext Finset.univ
  exact ⟨c, fun x => h1 x (Finset.mem_univ _),
    fun x y => h2 x (Finset.mem_univ _) y (Finset.mem_univ _)⟩

#print axioms lifted_mod_card
#print axioms rare_translate_card
#print axioms greedy_palette

def bitDifferences (d : ℕ) (a b : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i => a i ≠ b i

theorem bitDifferences_injective (d : ℕ) (a : Fin d → Bool) :
    Function.Injective (bitDifferences d a) := by
  intro b c h
  funext i
  have hh : a i ≠ b i ↔ a i ≠ c i := by
    have he : i ∈ bitDifferences d a b ↔ i ∈ bitDifferences d a c := by rw [h]
    simpa [bitDifferences] using he
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all

theorem binary_hamming_coloring (d t : ℕ) :
    ∃ c : (Fin d → Bool) → ℕ,
       (∀ b, c b < 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j) ∧
       ∀ a b, a ≠ b → c a = c b → t < (bitDifferences d a b).card := by
  let jRange := (Finset.range (t+1)).filter (fun j => 0 < j)
  let adj (a b : Fin d → Bool) := a ≠ b ∧ (bitDifferences d a b).card ≤ t
  have hsym (a b : Fin d → Bool) (h : adj a b) : adj b a := by
    obtain ⟨hne,hlt⟩ := h
    refine ⟨hne.symm,?_⟩
    have hs : bitDifferences d a b = bitDifferences d b a := by
      ext i
      simp [bitDifferences, ne_comm]
    simpa only [← hs] using hlt
  have hdeg (a : Fin d → Bool) :
      (Finset.univ.filter fun b => adj a b).card < 1 + ∑ j ∈ jRange, d.choose j := by
    let balls := jRange.biUnion fun j => (Finset.univ : Finset (Fin d)).powersetCard j
    have hmap : Set.MapsTo (bitDifferences d a) (↑(Finset.univ.filter fun b => adj a b)) ↑balls := by
      intro b hb
      have hy := (Finset.mem_filter.mp hb).2
      have hp : 0 < (bitDifferences d a b).card := by
        apply Finset.card_pos.mpr
        by_contra hn
        have hab : bitDifferences d a b = bitDifferences d a a := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simp [bitDifferences]
        exact hy.1 ((bitDifferences_injective d a hab).symm)
      apply Finset.mem_biUnion.mpr
      refine ⟨(bitDifferences d a b).card, ?_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy.2),hp⟩
    have hn := Finset.card_le_card_of_injOn (bitDifferences d a) hmap (bitDifferences_injective d a).injOn
    have hs : balls.card ≤ ∑ j ∈ jRange, d.choose j := by
      simpa [balls,Finset.card_powersetCard] using
        (Finset.card_biUnion_le (s:=jRange) (t:=fun j => (Finset.univ : Finset (Fin d)).powersetCard j))
    have hh := hn.trans hs
    omega
  obtain ⟨c,hpal,hprop⟩ := @greedy_palette (Fin d → Bool) inferInstance adj
    (fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (bitDifferences d a b).card ≤ t)))
    _ hsym (fun a h => h.1 rfl) hdeg
  refine ⟨c,hpal,?_⟩
  intro a b hab hc
  exact Nat.lt_of_not_ge (fun h => hprop a b ⟨hab,h⟩ hc)

#print axioms binary_hamming_coloring

/-- Total count of integer lifts of rare doubled translated residues. -/
theorem sum_count_from_rare_residues {L : Type*} (J : Finset ℕ) (K : Finset L)
    (R : L → Finset ℕ) (S : Finset ℕ) (M b : ℕ)
    (hb : ∀ k ∈ K, (R k).card ≤ b)
    (hr : ∀ s ∈ S, s < M*2 ∧
      ∃ z ∈ J, ∃ k ∈ K, ∃ r ∈ R k, s % M = (2*r+2*z) % M) :
    S.card ≤ 2 * J.card * K.card * b := by
  let U := J.biUnion fun z => K.biUnion fun k => (R k).image fun r => (2*r+2*z) % M
  have hS : S.card ≤ 2 * U.card := by
    apply lifted_mod_card
    intro s hs
    obtain ⟨hhi,z,hz,k,hk,r,hr',he⟩ := hr s hs
    exact ⟨hhi,Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr
      ⟨k,hk,Finset.mem_image.mpr ⟨r,hr',he.symm⟩⟩⟩⟩
  calc
    _ ≤ 2 * U.card := hS
    _ ≤ 2 * (J.card * K.card * b) :=
      Nat.mul_le_mul_left _ (rare_translate_card J K R M b hb)
    _ = _ := by simp [Nat.mul_assoc]

#print axioms sum_count_from_rare_residues
end OSP.Green25
