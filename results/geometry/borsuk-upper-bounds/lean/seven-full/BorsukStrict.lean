import BorsukNormalized
import BorsukAcuteBlocks
namespace OSP.Borsuk

theorem productLabels_eq (ds : List ℕ) : productLabels ds = OSP.BorsukAcuteBlocks.assembled ds := by
  induction ds with
  | nil => rfl
  | cons m ms ih =>
    change angularLabels m * productLabels ms =
      OSP.BorsukAcuteBlocks.labels m * OSP.BorsukAcuteBlocks.assembled ms
    rw [ih]
    rfl

theorem strict_against_old (H : LassakInput) (ds : List ℕ) (hds : OSP.BorsukAcuteBlocks.oldDims ds)
    (hsize : 7 ≤ ds.sum) : ∃ k, k < OSP.BorsukAcuteBlocks.oldProduct ds+1 ∧ BorsukUpper (ds.sum+1) k := by
  by_cases hhit : 7 ∈ ds ∨ 8 ∈ ds
  · refine ⟨productLabels ds+1, ?_, borsuk_product_list H ds ?_⟩
    · rw [productLabels_eq]
      have h := (OSP.BorsukAcuteBlocks.product_comparison ds hds).2 hhit
      omega
    · intro m hm
      rcases hds m hm with rfl|rfl|rfl <;> decide
  · have hall : ∀ d ∈ ds, d=1 := by
      intro m hm
      rcases hds m hm with e|rfl|rfl
      · exact e
      · exact False.elim (hhit (Or.inl hm))
      · exact False.elim (hhit (Or.inr hm))
    let t := ds.sum-7
    let es := 7 :: List.replicate t 1
    have hd : 7+t=ds.sum := by dsimp [t]; omega
    have hr := OSP.BorsukAcuteBlocks.replicate_ones t
    have hs : es.sum=ds.sum := by
      change 7+(List.replicate t 1).sum=ds.sum
      omega
    have hallowed : ∀ m ∈ es, m=1 ∨ 7≤m := by
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact Or.inr (by decide)
      · exact Or.inl (List.eq_of_mem_replicate hm)
    have hlt : productLabels es < OSP.BorsukAcuteBlocks.oldProduct ds := by
      have ho := OSP.BorsukAcuteBlocks.all_ones ds hall
      rw [productLabels_eq]
      change 78 * OSP.BorsukAcuteBlocks.assembled (List.replicate t 1) <
        OSP.BorsukAcuteBlocks.oldProduct ds
      rw [hr.2, ho.2, ←ho.1, ←hd, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 78 < 2^7) (Nat.pow_pos (by decide))
    refine ⟨productLabels es+1, by omega, ?_⟩
    rw [← hs]
    exact borsuk_product_list H es hallowed

#print axioms strict_against_old
end OSP.Borsuk
