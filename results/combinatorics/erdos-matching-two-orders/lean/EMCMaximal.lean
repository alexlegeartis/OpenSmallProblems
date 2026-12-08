import EMCShift

open Finset Function
open scoped BigOperators
namespace OSP.EMC

def edgeWeight (e : Edge) : ℕ := ∑ x ∈ e, x
def familyWeight (F : Family) : ℕ := ∑ e ∈ F, edgeWeight e

theorem replaced_weight_lt {e : Edge} {i j : ℕ} (h : i<j) (hj : j∈e) (hi : i∉e) :
    edgeWeight (replace i j e) < edgeWeight e := by
  have H : j + edgeWeight (e.erase j) = edgeWeight e := by
    conv_rhs => rw [← insert_erase hj]
    exact (sum_insert (f := fun x : ℕ => x) (notMem_erase j e)).symm
  rw [edgeWeight,replace,sum_insert (fun hh => hi (mem_of_mem_erase hh))]
  change i + edgeWeight (e.erase j) < edgeWeight e
  omega

theorem shift_weight_lt {F : Family} {i j : ℕ} (hij : i<j) {e : Edge} (he : e∈F)
    (hm : Moves F i j e) : familyWeight (shift F i j) < familyWeight F := by
  classical
  unfold familyWeight shift
  rw [sum_image (shiftedEdge_inj F i j)]
  exact Finset.sum_lt_sum
    (fun x _ => by
      by_cases h : Moves F i j x
      · rw [shiftedEdge,if_pos h]
        exact (replaced_weight_lt hij h.1 h.2.1).le
      · rw [shiftedEdge,if_neg h])
    ⟨e,he,by rw [shiftedEdge,if_pos hm]; exact replaced_weight_lt hij hm.1 hm.2.1⟩

theorem exists_shifted_same_card {F E : Family} (hU : UniformOn n r F) (hCap : Capped s F)
    (hEF : E ⊆ F) (hE : Shifted E) :
    ∃ G : Family, E ⊆ G ∧ UniformOn n r G ∧ Capped s G ∧ Shifted G ∧ G.card=F.card := by
  classical
  let valid (m : ℕ) : Prop := ∃ G : Family, E ⊆ G ∧ UniformOn n r G ∧ Capped s G ∧
    G.card=F.card ∧ familyWeight G = m
  have hex : ∃ m, valid m := ⟨familyWeight F,F,hEF,hU,hCap,rfl,rfl⟩
  obtain ⟨G,hEG,hUG,hCG,hcG,hwG⟩ := Nat.find_spec hex
  refine ⟨G,hEG,hUG,hCG,?_,hcG⟩
  intro i j e hij he hj hi
  by_contra hn
  have hvalid : valid (familyWeight (shift G i j)) :=
    ⟨shift G i j,shift_preserves_shifted_subfamily hEG hE hij,shift_uniform hUG hij,
      shift_capped hij hCG,(shift_card G i j).trans hcG,rfl⟩
  have hlt := shift_weight_lt hij he ⟨hj,hi,hn⟩
  rw [hwG] at hlt
  exact (Nat.find_min' hex hvalid).not_gt hlt

theorem shifted_same_card {F : Family} (hU : UniformOn n r F) (hCap : Capped s F) :
    ∃ G : Family, UniformOn n r G ∧ Capped s G ∧ Shifted G ∧ G.card=F.card := by
  obtain ⟨G,_,h1,h2,h3,h4⟩ := exists_shifted_same_card hU hCap
    (E:=∅) (empty_subset _) (by simp [Shifted])
  exact ⟨G,h1,h2,h3,h4⟩

theorem shifted_maximal_extension {F : Family} (hU : UniformOn n r F) (hCap : Capped s F)
    (hSh : Shifted F) :
    ∃ G : Family, F ⊆ G ∧ UniformOn n r G ∧ Capped s G ∧ Shifted G ∧ Maximal n r s G := by
  classical
  let U := (range n).powersetCard r
  let B := U.powerset.filter (fun G : Family => F ⊆ G ∧ Capped s G)
  have hB : B.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (uniform_iff_subset.mp hU),Subset.rfl,hCap⟩⟩
  obtain ⟨G,hGB,hGmax⟩ := Finset.exists_max_image B (fun G : Family => G.card) hB
  have ⟨hGU,hFsub,hGc⟩ := mem_filter.mp hGB
  have hG : UniformOn n r G := uniform_iff_subset.mpr (mem_powerset.mp hGU)
  obtain ⟨H,hFH,hUH,hCH,hSH,hcH⟩ := exists_shifted_same_card hG hGc hFsub hSh
  refine ⟨H,hFH,hUH,hCH,hSH,?_⟩
  intro e hE hEn hnew
  have hbig : insert e H ∈ B :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hE,uniform_iff_subset.mp hUH⟩),
      hFH.trans (subset_insert ..), hnew⟩
  have hSize := hGmax (insert e H) hbig
  rw [card_insert_of_notMem hEn,hcH] at hSize
  omega

#print axioms shifted_same_card
#print axioms shifted_maximal_extension
end OSP.EMC
