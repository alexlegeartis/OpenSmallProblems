import EMCFamily
import Mathlib.Data.Fintype.EquivFin

open Finset Function
open scoped BigOperators
namespace OSP.EMC

def through (v : ℕ) (F : Family) : Family := F.filter (fun e => v∈e)
def linkAt (v : ℕ) (F : Family) : Family := (through v F).image (fun e => e.erase v)

theorem avoiding_through_card (v : ℕ) (F : Family) :
    (avoiding v F).card + (through v F).card = F.card := by
  simpa [avoiding,through,add_comm] using
    (Finset.card_filter_add_card_filter_not (s:=F) (p:=fun e => v∈e))

theorem link_card (v : ℕ) (F : Family) : (linkAt v F).card = (through v F).card := by
  unfold linkAt
  apply card_image_of_injOn
  intro e he f hf h
  exact (insert_erase (mem_filter.mp he).2).symm.trans
    ((congrArg (insert v) h).trans (insert_erase (mem_filter.mp hf).2))

theorem link_card_split (v : ℕ) (F : Family) :
    F.card = (avoiding v F).card + (linkAt v F).card := by
  rw [link_card,avoiding_through_card]

theorem link_mem {v : ℕ} {F : Family} {e : Edge} (h : e ∈ linkAt v F) :
    v∉e ∧ insert v e ∈ F := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact ⟨notMem_erase v f,by rw [insert_erase (mem_filter.mp hf).2]; exact (mem_filter.mp hf).1⟩

theorem avoiding_top_uniform {F : Family} (h : UniformOn (n+1) r F) :
    UniformOn n r (avoiding n F) := by
  intro e he
  have ⟨heF,hn⟩ := mem_filter.mp he
  refine ⟨?_,(h e heF).2⟩
  intro x hx
  apply mem_range.mpr
  have hh := mem_range.mp ((h e heF).1 hx)
  by_contra! hnx
  have hxj : x=n := by omega
  exact hn (hxj ▸ hx)

theorem link_top_uniform {F : Family} (h : UniformOn (n+1) r F) :
    UniformOn n (r-1) (linkAt n F) := by
  intro e he
  have ⟨hn,hF⟩ := link_mem he
  have hh := h _ hF
  refine ⟨?_,?_⟩
  · intro x hx
    have hlt := mem_range.mp (hh.1 (mem_insert_of_mem hx))
    have hne : x≠n := fun he => hn (he ▸ hx)
    exact mem_range.mpr (by omega)
  · have hc := hh.2
    rw [card_insert_of_notMem hn] at hc
    omega

theorem top_link_capped {F : Family} (hsz : r*(s+1)≤n)
    (hF : UniformOn (n+1) r F) (hSh : Shifted F) (hCap : Capped s F) :
    Capped s (linkAt n F) := by
  classical
  intro hmatch
  obtain ⟨X,hX,hXm,hXc⟩ := hmatch
  obtain ⟨M,hM,hMc⟩ := exists_subset_card_eq hXc
  have hMF := hM.trans hX
  have hm := matching_mono hM hXm
  have hU := link_top_uniform hF
  let Used : Finset ℕ := M.biUnion id
  have hused : Used ⊆ range n := by
    intro y hy
    obtain ⟨e,he,hye⟩ := mem_biUnion.mp hy
    exact (hU e (hMF he)).1 hye
  have hcount : Used.card ≤ (s+1)*(r-1) := calc
    _ ≤ ∑ e ∈ M, e.card := card_biUnion_le
    _ = _ := by
      rw [sum_congr rfl (g := fun _ => r-1) (fun e he => (hU e (hMF he)).2)]
      simp [hMc]
  let U := range n \ Used
  have hUsize : M.card ≤ U.card := by
    rw [hMc,show U.card = n-Used.card by simp [U,card_sdiff_of_subset hused]]
    have hr : 0<r := by
      obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<M.card)
      have h := (hF _ (link_mem (hMF he)).2).2
      rw [card_insert_of_notMem (link_mem (hMF he)).1] at h
      omega
    have hmul : (s+1)*(r-1) + (s+1) = r*(s+1) := by
      obtain ⟨r',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      simp [Nat.mul_succ,Nat.succ_mul,Nat.mul_comm] <;> omega
    omega
  have hEU : Fintype.card M ≤ Fintype.card U := by simpa using hUsize
  let chooseV : M ↪ U := Classical.choice (Function.Embedding.nonempty_of_card_le hEU)
  let extend : M → Edge := fun e => insert (chooseV e).val e.val
  have hchosen (e : M) : (chooseV e).val < n ∧ (chooseV e).val ∉ Used := by
    have h := mem_sdiff.mp (chooseV e).property
    exact ⟨mem_range.mp h.1,h.2⟩
  have hmUsed (e : M) : e.val ⊆ Used := fun y hy => mem_biUnion.mpr ⟨e.val,e.property,hy⟩
  have heF (e : M) : extend e ∈ F := by
    have he := link_mem (hMF e.property)
    have hnot : (chooseV e).val ∉ insert n e.val := by
      intro hh
      rcases mem_insert.mp hh with hh|hh
      · exact (hchosen e).1.ne hh
      · exact (hchosen e).2 (hmUsed e hh)
    have ha := hSh (hchosen e).1 he.2 (mem_insert_self ..) hnot
    simpa only [replace,erase_insert he.1] using ha
  have heDis (e f : M) (hef : e≠f) : Disjoint (extend e) (extend f) := by
    rw [Finset.disjoint_left]
    intro y hye hyf
    rcases mem_insert.mp hye with hy|hy <;> rcases mem_insert.mp hyf with hy'|hy'
    · exact hef (chooseV.injective (Subtype.ext (hy.symm.trans hy')))
    · exact (hchosen e).2 (hy ▸ hmUsed f hy')
    · exact (hchosen f).2 (hy' ▸ hmUsed e hy)
    · exact Finset.disjoint_left.mp (matchingDisjoint hm e.property f.property
        (fun he => hef (Subtype.ext he))) hy hy'
  have hein : Injective extend := by
    intro e f hh
    by_contra hn
    have he := heDis e f hn
    have hmem : (chooseV e).val ∈ extend e := mem_insert_self ..
    exact Finset.disjoint_left.mp he hmem (hh ▸ hmem)
  let M' := M.attach.image extend
  have hM'c : M'.card = M.card := by
    rw [show M' = M.attach.image extend by rfl,card_image_of_injective _ hein,card_attach]
  apply hCap
  refine ⟨M',?_,?_,by omega⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact heF f
  · intro e he f hf hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact heDis u v (fun h => hn (congrArg extend h))

theorem top_card_split {F : Family} (hsz : r*(s+1)≤n)
    (hF : UniformOn (n+1) r F) (hSh : Shifted F) (hCap : Capped s F) :
    ∃ D L : Family, UniformOn n r D ∧ Capped s D ∧ UniformOn n (r-1) L ∧
      Capped s L ∧ F.card = D.card + L.card :=
  ⟨avoiding n F,linkAt n F,avoiding_top_uniform hF,capped_mono (avoiding_subset ..) hCap,
    link_top_uniform hF,top_link_capped hsz hF hSh hCap,link_card_split n F⟩

#print axioms top_card_split
end OSP.EMC
