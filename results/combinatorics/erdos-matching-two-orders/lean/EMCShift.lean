import EMCFamily

open Finset Function
open scoped BigOperators
namespace OSP.EMC

def Moves (F : Family) (i j : ℕ) (e : Edge) : Prop :=
  j∈e ∧ i∉e ∧ replace i j e ∉ F

instance (F : Family) (i j : ℕ) (e : Edge) : Decidable (Moves F i j e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def shiftedEdge (F : Family) (i j : ℕ) (e : Edge) :=
  if Moves F i j e then replace i j e else e

def shift (F : Family) (i j : ℕ) : Family := F.image (shiftedEdge F i j)

theorem shiftedEdge_inj (F : Family) (i j : ℕ) :
    Set.InjOn (shiftedEdge F i j) (F : Set Edge) := by
  intro e he f hf h
  change e ∈ F at he
  change f ∈ F at hf
  by_cases hE : Moves F i j e <;> by_cases hF : Moves F i j f <;>
    simp only [shiftedEdge,hE,hF,if_true,if_false] at h
  · rw [← replace_revert hE.1 hE.2.1,← replace_revert hF.1 hF.2.1,h]
  · exact (hE.2.2 (h.symm ▸ hf)).elim
  · exact (hF.2.2 (h ▸ he)).elim
  · exact h

theorem shift_card (F : Family) (i j : ℕ) : (shift F i j).card = F.card :=
  card_image_of_injOn (shiftedEdge_inj F i j)

theorem shift_uniform {F : Family} (h : UniformOn n r F) {i j : ℕ} (hij : i<j) :
    UniformOn n r (shift F i j) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  by_cases hm : Moves F i j f
  · simp only [shiftedEdge,if_pos hm]
    exact ⟨replace_subset_range hij hm.1 (h f hf).1, (replace_card hm.1 hm.2.1).trans (h f hf).2⟩
  · simpa only [shiftedEdge,if_neg hm] using h f hf

theorem new_edge {F : Family} {i j : ℕ} {e : Edge} (he : e ∈ shift F i j) (hn : e ∉ F) :
    ∃ a ∈ F, Moves F i j a ∧ e = replace i j a := by
  obtain ⟨a,ha,he⟩ := mem_image.mp he
  by_cases hm : Moves F i j a
  · exact ⟨a,ha,hm,by simpa [shiftedEdge,hm] using he.symm⟩
  · rw [shiftedEdge,if_neg hm] at he
    exact (hn (he ▸ ha)).elim

theorem mem_shift_if_old {F : Family} {i j : ℕ} {e : Edge} (hE : e∈F)
    (hm : ¬ Moves F i j e) : e ∈ shift F i j :=
  mem_image.mpr ⟨e,hE,if_neg hm⟩

theorem new_has_i {F : Family} {i j : ℕ} {e : Edge} (he : e ∈ shift F i j) (hn : e ∉ F) :
    i∈e := by
  obtain ⟨a,ha,hm,rfl⟩ := new_edge he hn
  exact mem_insert_self ..

theorem old_j_retained {F : Family} {i j : ℕ} {e : Edge} (hij : i<j) (he : e ∈ shift F i j)
    (hj : j∈e) (hi : i∉e) : e ∈ F ∧ replace i j e ∈ F := by
  obtain ⟨a,ha,hmove⟩ := mem_image.mp he
  by_cases hm : Moves F i j a
  · exact (hi (hmove ▸ (show i∈shiftedEdge F i j a by simp [shiftedEdge,hm,replace]))).elim
  · rw [shiftedEdge,if_neg hm] at hmove
    subst e
    exact ⟨ha,by by_contra hn; exact hm ⟨hj,hi,hn⟩⟩

theorem restore_disjoint {i j : ℕ} {a b : Edge} (h : Disjoint (replace i j a) b) (hj : j∉b) :
    Disjoint a b := by
  rw [Finset.disjoint_left] at *
  intro z hza hzb
  apply h (a := z) _ hzb
  exact mem_replace.mpr (Or.inr ⟨(fun e => hj (e ▸ hzb)),hza⟩)

theorem swapped_disjoint {i j : ℕ} {a b : Edge}
    (h : Disjoint (replace i j a) b) (hi : i∉a) :
    Disjoint a (replace i j b) := by
  rw [Finset.disjoint_left] at *
  intro z hza hzb
  rcases mem_replace.mp hzb with hz|⟨hj,hzb⟩
  · exact hi (hz ▸ hza)
  · exact h (mem_replace.mpr (Or.inr ⟨hj,hza⟩)) hzb

theorem unshift_matching {F : Family} {i j k : ℕ} (hij : i<j)
    (h : HasMatching k (shift F i j)) : HasMatching k F := by
  classical
  obtain ⟨M,hM,hm,hc⟩ := h
  by_cases hSub : M ⊆ F
  · exact ⟨M,hSub,hm,hc⟩
  obtain ⟨e,he,hen⟩ : ∃ e∈M, e∉F := by
    simpa [Finset.subset_iff] using hSub
  obtain ⟨a,ha,hma,hea⟩ := new_edge (hM he) hen
  let R := M.erase e
  have hRsub : R ⊆ M := erase_subset ..
  have hei : i∈e := hea ▸ mem_insert_self ..
  have hRdis (b : Edge) (hb : b∈R) : Disjoint e b :=
    matchingDisjoint hm he (hRsub hb) ((mem_erase.mp hb).1.symm)
  have hRni (b : Edge) (hb : b∈R) : i∉b :=
    fun hh => Finset.disjoint_left.mp (hRdis b hb) hei hh
  have hRF : R ⊆ F := by
    intro b hb
    by_contra hn
    exact hRni b hb (new_has_i (hM (hRsub hb)) hn)
  have hRc : R.card+1=M.card := by
    dsimp [R]
    rw [card_erase_of_mem he]
    have hp := card_pos.mpr ⟨e,he⟩
    omega
  by_cases hJ : ∃ b∈R, j∈b
  · obtain ⟨b,hb,hbj⟩ := hJ
    let W := R.erase b
    have hWsub : W ⊆ R := erase_subset ..
    have hb' : replace i j b ∈ F :=
      (old_j_retained hij (hM (hRsub hb)) hbj (hRni b hb)).2
    let b' := replace i j b
    have hbi : i∈b' := mem_insert_self ..
    have hWnj (z : Edge) (hz : z∈W) : j∉z :=
      fun hh => Finset.disjoint_left.mp (matchingDisjoint hm (hRsub hb) (hRsub (hWsub hz))
        ((mem_erase.mp hz).1.symm)) hbj hh
    have haW : a∉W := fun hh => hWnj a hh hma.1
    have hbW : b'∉W := fun hh => hRni b' (hWsub hh) hbi
    have hab : a≠b' := fun hh => hma.2.1 (hh ▸ hbi)
    have hWc : W.card+1=R.card := by
      dsimp [W]
      rw [card_erase_of_mem hb]
      have hp := card_pos.mpr ⟨b,hb⟩
      omega
    have hMb : Matching (insert b' W) := by
      apply matching_insert_iff.mpr
      refine ⟨matching_mono (hWsub.trans hRsub) hm,fun z hz _ => ?_⟩
      apply replace_disjoint_of_new _ (hRni z (hWsub hz))
      exact matchingDisjoint hm (hRsub hb) (hRsub (hWsub hz)) ((mem_erase.mp hz).1.symm)
    have hMa : Matching (insert a (insert b' W)) := by
      apply matching_insert_iff.mpr
      refine ⟨hMb,fun z hz _ => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · apply swapped_disjoint _ hma.2.1
        simpa only [← hea] using hRdis b hb
      · apply restore_disjoint (i:=i) _ (hWnj z hz)
        simpa only [← hea] using hRdis z (hWsub hz)
    refine ⟨insert a (insert b' W),insert_subset_iff.mpr
      ⟨ha,insert_subset_iff.mpr ⟨hb',hWsub.trans hRF⟩⟩,hMa,?_⟩
    rw [card_insert_of_notMem (by simpa [hab] using haW),card_insert_of_notMem hbW]
    omega
  · have hnJ (z : Edge) (hz : z∈R) : j∉z := fun hh => hJ ⟨z,hz,hh⟩
    have haR : a∉R := fun hh => hnJ a hh hma.1
    have hMa : Matching (insert a R) := by
      apply matching_insert_iff.mpr
      refine ⟨matching_mono hRsub hm,fun z hz _ => ?_⟩
      apply restore_disjoint (i:=i) _ (hnJ z hz)
      simpa only [← hea] using hRdis z hz
    refine ⟨insert a R,insert_subset_iff.mpr ⟨ha,hRF⟩,hMa,?_⟩
    rw [card_insert_of_notMem haR,hRc]
    exact hc

theorem shift_capped {F : Family} {i j : ℕ} (hij : i<j) (h : Capped s F) :
    Capped s (shift F i j) := fun h' => h (unshift_matching hij h')

theorem shift_preserves_shifted_subfamily {F G : Family} (hFG : F ⊆ G) (hSh : Shifted F)
    {i j : ℕ} (hij : i<j) : F ⊆ shift G i j := by
  intro e he
  apply mem_shift_if_old (hFG he)
  intro hm
  exact hm.2.2 (hFG (hSh hij he hm.1 hm.2.1))

#print axioms unshift_matching
end OSP.EMC
