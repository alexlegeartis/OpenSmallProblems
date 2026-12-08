import EMCBase

open Finset Function
open scoped BigOperators
namespace OSP.EMC

theorem matching_mono {M N : Family} (h : M ⊆ N) (hN : Matching N) : Matching M :=
  fun x hx y hy hxy => hN (h hx) (h hy) hxy

theorem capped_mono {F G : Family} (h : F ⊆ G) (hG : Capped s G) : Capped s F :=
  fun ⟨M,hM,hm,hc⟩ => hG ⟨M,hM.trans h,hm,hc⟩

theorem matchingDisjoint {M : Family} (hM : Matching M) {x y : Edge}
    (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) : Disjoint x y :=
  hM hx hy hxy

theorem matching_insert_iff {M : Family} {x : Edge} :
    Matching (insert x M) ↔ Matching M ∧ ∀ y ∈ M, x ≠ y → Disjoint x y := by
  constructor
  · intro h
    exact ⟨matching_mono (subset_insert ..) h,fun y hy hxy =>
      matchingDisjoint h (mem_insert_self ..) (mem_insert_of_mem hy) hxy⟩
  · rintro ⟨h,h'⟩ y hy z hz hne
    change y ∈ insert x M at hy
    change z ∈ insert x M at hz
    rcases mem_insert.mp hy with hyx|hym
    · subst y
      rcases mem_insert.mp hz with hzx|hzm
      · exact (hne hzx.symm).elim
      · exact h' z hzm hne
    · rcases mem_insert.mp hz with hzx|hzm
      · subst z
        exact (h' y hym hne.symm).symm
      · exact matchingDisjoint h hym hzm hne

theorem uniform_mono {F G : Family} (h : F ⊆ G) (hG : UniformOn n r G) :
    UniformOn n r F := fun _ he => hG _ (h he)

theorem uniform_pad {F : Family} (hn : n ≤ m) (h : UniformOn n r F) :
    UniformOn m r F := by
  intro e he
  exact ⟨(h _ he).1.trans (range_mono hn),(h _ he).2⟩

theorem uniform_iff_subset {F : Family} : UniformOn n r F ↔ F ⊆ (range n).powersetCard r := by
  simp [UniformOn, Finset.subset_iff, mem_powersetCard]

theorem uniform_card_le_choose {F : Family} (h : UniformOn n r F) : F.card ≤ n.choose r := by
  simpa using card_le_card (uniform_iff_subset.mp h)

theorem avoiding_subset (v : ℕ) (F : Family) : avoiding v F ⊆ F := filter_subset ..

theorem lacking_ONE {F : Family} (hs : 0<s) (h : ¬ ONE s F) : Capped (s-1) (avoiding 0 F) := by
  unfold ONE Capped at *
  rwa [show s-1+1=s by omega]

theorem replace_card {i j : ℕ} {e : Edge} (hj : j∈e) (hi : i∉e) :
    (replace i j e).card = e.card := by
  rw [replace,card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)),card_erase_of_mem hj]
  have hh := card_pos.mpr ⟨j,hj⟩
  omega

theorem replace_subset_range {i j n : ℕ} {e : Edge} (hij : i<j) (hj : j∈e) (he : e⊆range n) :
    replace i j e ⊆ range n :=
  insert_subset_iff.mpr ⟨mem_range.mpr (hij.trans (mem_range.mp (he hj))),
    (erase_subset _ _).trans he⟩

theorem replace_revert {i j : ℕ} {e : Edge} (hj : j∈e) (hi : i∉e) :
    replace j i (replace i j e) = e := by
  unfold replace
  rw [erase_insert (fun h => hi (mem_of_mem_erase h)),insert_erase hj]

theorem mem_replace {i j z : ℕ} {e : Edge} :
    z ∈ replace i j e ↔ z=i ∨ z≠j ∧ z∈e := by simp [replace]

theorem replace_disjoint_of_new {i j : ℕ} {e f : Edge} (h : Disjoint e f) (hi : i∉f) :
    Disjoint (replace i j e) f := by
  rw [Finset.disjoint_left] at *
  intro z hz hf
  rcases mem_replace.mp hz with rfl|hz
  · exact hi hf
  · exact h hz.2 hf

theorem original_subset_insert_replace {i j : ℕ} {e : Edge} :
    e ⊆ insert j (replace i j e) := by
  intro z hz
  by_cases hj : z=j
  · exact mem_insert.mpr (Or.inl hj)
  · exact mem_insert.mpr (Or.inr (mem_replace.mpr (Or.inr ⟨hj,hz⟩)))

#print axioms uniform_card_le_choose
end OSP.EMC
