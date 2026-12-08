import EMCLink

open Finset Function
namespace OSP.EMC

def removeZero (e : Edge) : Edge := e.image Nat.pred
def liftOne (e : Edge) : Edge := e.image Nat.succ

theorem liftOne_removeZero {e : Edge} (h0 : 0∉e) : liftOne (removeZero e) = e := by
  ext z
  simp only [liftOne,removeZero,mem_image]
  constructor
  · rintro ⟨u,⟨v,hv,rfl⟩,hv'⟩
    rw [Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (fun h => h0 (h ▸ hv)))] at hv'
    simpa only [← hv'] using hv
  · intro h
    exact ⟨z.pred,⟨z,h,rfl⟩,Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (fun he => h0 (he ▸ h)))⟩

theorem liftOne_injective : Injective liftOne := by
  intro e f h
  ext x
  have hh : ∀ t, t∈e ↔ Nat.succ t∈liftOne e := fun t => by simp [liftOne]
  have hh' : ∀ t, t∈f ↔ Nat.succ t∈liftOne f := fun t => by simp [liftOne]
  rw [hh,hh',h]

theorem liftOne_disjoint {a b : Edge} (h : Disjoint a b) : Disjoint (liftOne a) (liftOne b) := by
  rw [Finset.disjoint_left] at *
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,he⟩ := mem_image.mp hz'
  exact h hx ((Nat.succ.inj he) ▸ hy)

theorem removeZero_card {e : Edge} (h0 : 0∉e) : (removeZero e).card=e.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  change x∈e at hx
  change y∈e at hy
  have he (z : ℕ) (hz : z∈e) : z.pred.succ=z :=
    Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (fun h => h0 (h ▸ hz)))
  rw [← he x hx,← he y hy,h]

theorem nonONE_card_split {F : Family} (hs : 0<s)
    (h : UniformOn (n+1) r F) (hNo : ¬ ONE s F) :
    ∃ D : Family, UniformOn n r D ∧ Capped (s-1) D ∧ F.card ≤ D.card+n.choose (r-1) := by
  classical
  let A := avoiding 0 F
  let D := A.image removeZero
  have h_Az (e : Edge) (he : e∈A) : 0∉e := (mem_filter.mp he).2
  have himage : D.card = A.card := by
    apply card_image_of_injOn
    intro e he f hf hEq
    exact (liftOne_removeZero (h_Az e he)).symm.trans
      ((congrArg liftOne hEq).trans (liftOne_removeZero (h_Az f hf)))
  have h_Du : UniformOn n r D := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have hU := h f ((mem_filter.mp hf).1)
    refine ⟨?_,(removeZero_card (h_Az f hf)).trans hU.2⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hn := mem_range.mp (hU.1 hz)
    have hp : 0<z := Nat.pos_of_ne_zero (fun he => h_Az f hf (he ▸ hz))
    exact mem_range.mpr (by have := Nat.succ_pred_eq_of_pos hp; omega)
  have h_Dcap : Capped (s-1) D := by
    intro ⟨M,hMD,hMm,hMc⟩
    apply lacking_ONE hs hNo
    refine ⟨M.image liftOne,?_,?_,?_⟩
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      obtain ⟨z,hz,he⟩ := mem_image.mp (hMD hf)
      rw [← he,liftOne_removeZero (h_Az z hz)]
      exact hz
    · intro e he f hf hne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
      exact liftOne_disjoint (matchingDisjoint hMm hx hy (fun he => hne (congrArg liftOne he)))
    · rw [card_image_of_injective _ liftOne_injective]
      exact hMc
  let L := (linkAt 0 F).image removeZero
  have h_Lz (e : Edge) (he : e ∈ linkAt 0 F) : 0∉e := (link_mem he).1
  have hLcount : L.card = (linkAt 0 F).card := by
    apply card_image_of_injOn
    intro e he f hf hEq
    exact (liftOne_removeZero (h_Lz e he)).symm.trans
      ((congrArg liftOne hEq).trans (liftOne_removeZero (h_Lz f hf)))
  have h_Lu : UniformOn n (r-1) L := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have hU := h _ (link_mem hf).2
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have hn := mem_range.mp (hU.1 (mem_insert_of_mem hz))
      have hp : 0<z := Nat.pos_of_ne_zero (fun he => h_Lz f hf (he ▸ hz))
      exact mem_range.mpr (by have := Nat.succ_pred_eq_of_pos hp; omega)
    · rw [removeZero_card (h_Lz f hf)]
      have he := hU.2
      rw [card_insert_of_notMem (h_Lz f hf)] at he
      omega
  refine ⟨D,h_Du,h_Dcap,?_⟩
  rw [link_card_split 0 F,himage,← hLcount]
  exact Nat.add_le_add_left (uniform_card_le_choose h_Lu) _

#print axioms nonONE_card_split
end OSP.EMC
