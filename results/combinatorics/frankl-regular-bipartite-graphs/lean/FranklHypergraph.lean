import FranklGraphEquiv
import FranklTapeTypes
import FranklPositionLaw
import FranklReadout
import FranklOrbitCount
import FranklPoolScheme

open Finset Function
open scoped BigOperators
namespace OSP.Frankl.ReadScheme
noncomputable section

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β]
variable (S : ReadScheme P I)
variable {k : ℕ}

abbrev OutTape (m : P→β→ℕ) := ↥(tapeTypes (k:=k) m)

def edge (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    (w : OutTape (k:=k) m) : Finset (S.Coord k) := by
  classical
  exact univ.filter (S.Test data mark w.val)

@[simp] theorem mem_edge (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    (w : OutTape (k:=k) m) (o : S.Coord k) :
    o∈S.edge data mark m w ↔ S.Test data mark w.val o := by
  classical
  simp [edge]

theorem edge_injective (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    (hdata : ∀ u v, (∀ i, data u i ↔ data v i) → u=v)
    (hfree : ∀ w : OutTape (k:=k) m, ∀ p, ∃ j, ¬mark (w.val p j)) :
    Injective (S.edge data mark m (k:=k)) := by
  intro u v h
  apply Subtype.ext
  funext p j
  apply hdata
  intro i
  rw [S.recover_bit (data:=data) (mark:=mark) (hfree u) p i j,S.recover_bit (data:=data) (mark:=mark) (hfree v) p i j]
  apply forall_congr'
  intro f
  exact (S.mem_edge data mark m u ⟨p,i,j,f⟩).symm.trans
    ((by rw [h] : (⟨p,i,j,f⟩ : S.Coord k) ∈ S.edge data mark m u ↔ _).trans
      (S.mem_edge data mark m v ⟨p,i,j,f⟩))

def tapePermute (m : P→β→ℕ) (σ : P→Equiv.Perm (Fin k)) :
    Equiv.Perm (OutTape (k:=k) m) where
  toFun w := ⟨fun p j => w.val p (σ p j), (mem_tapeTypes m _).mpr (fun p b =>
    (histogram_perm (w.val p) (σ p) b).trans ((mem_tapeTypes m w.val).mp w.property p b))⟩
  invFun w := ⟨fun p j => w.val p ((σ p).symm j), (mem_tapeTypes m _).mpr (fun p b =>
    (histogram_perm (w.val p) (σ p).symm b).trans ((mem_tapeTypes m w.val).mp w.property p b))⟩
  left_inv w := by
    apply Subtype.ext; funext p j
    exact congrArg (w.val p) ((σ p).apply_symm_apply j)
  right_inv w := by
    apply Subtype.ext; funext p j
    exact congrArg (w.val p) ((σ p).symm_apply_apply j)

theorem permute_incidence (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    (σ : P→Equiv.Perm (Fin k)) (w : OutTape (k:=k) m) (o : S.Coord k) :
    incidence (S.edge data mark m) (tapePermute m σ w) ((Coord.permute S σ).symm o) ↔
      incidence (S.edge data mark m) w o := by
  simp only [incidence,mem_edge]
  change S.Test data mark (fun p j => w.val p (σ p j)) _ ↔ _
  rw [S.test_permute,(Coord.permute S σ).apply_symm_apply]

theorem edge_transitive (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ) :
    Bipartite.ShoreTransitive (incidence (S.edge data mark m (k:=k))) := by
  intro u v
  obtain ⟨σ,hσ⟩ := tapeTypes_permutable v.property u.property
  exact ⟨tapePermute m σ,(Coord.permute S σ).symm,Subtype.ext (funext (fun p => funext (hσ p))),
    fun w o => S.permute_incidence data mark m σ w o⟩

theorem exact_has_state (m : P→β→ℕ) (w : OutTape (k:=k) m) (p : P) (b : β)
    (hb : 0<m p b) : ∃ i, w.val p i=b := by
  have h := (mem_tapeTypes m w.val).mp w.property p b
  have hp : 0 < (univ.filter (fun i => w.val p i=b)).card := by
    change 0<histogram (w.val p) b
    rw [h]
    exact hb
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem point_shore_common (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    {t : ℕ} (top : β) (hdata : ∀ i, data top i) (hm : ∀ p, ∑ b,m p b=k)
    (hTop : ∀ p, t≤m p top)
    (X : Finset (S.Coord k)) (hX : X.card≤t) :
    ∃ e : OutTape (k:=k) m, ∀ o∈X, incidence (S.edge data mark m) e o := by
  classical
  let pins (p : P) := (X.filter (fun o => o.1=p)).image (fun o => o.2.2.1)
  have hp (p : P) : (pins p).card ≤ m p top :=
    (card_image_le.trans ((card_filter_le X _).trans hX)).trans (hTop p)
  obtain ⟨w,hw,hpins⟩ := tapeTypes_pin m hm top pins hp
  refine ⟨⟨w,hw⟩,fun o ho => (S.mem_edge ..).mpr (Or.inl ?_)⟩
  have hpos : w o.1 o.2.2.1=top :=
    hpins o.1 o.2.2.1 (mem_image_of_mem _ (mem_filter.mpr ⟨ho,rfl⟩))
  change data (w o.1 o.2.2.1) o.2.1
  rw [hpos]
  exact hdata o.2.1

/-- If one orbit has at least t mask pools, those pools can be assigned
injectively to any t generator tapes. The assigned marker-present positions
then specify a single output coordinate in all those edge sets. -/
theorem edge_shore_common (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    {t : ℕ} (hk : 0<k) (top : β) (hMark : mark top) (hTop : ∀ p, 0<m p top)
    (p : P) (i : I) (hmask : t≤(S.mask p i).card)
    (E : Finset (OutTape (k:=k) m)) (hE : E.card≤t) :
    ∃ o : S.Coord k, ∀ e∈E, incidence (S.edge data mark m) e o := by
  classical
  let M := ↥(S.mask p i)
  have hLe : Fintype.card ↥E ≤ Fintype.card M := by
    simpa only [M,Fintype.card_coe] using hE.trans hmask
  let assign : ↥E ↪ M := Classical.choice (Function.Embedding.nonempty_of_card_le hLe)
  have hsample (e : ↥E) : ∃ j, e.val.val (assign e).val j=top :=
    exact_has_state m e.val (assign e).val top (hTop _)
  choose sample hs using hsample
  let sel : M → Fin k := fun q =>
    if hq : ∃ e : ↥E, assign e=q then sample (Classical.choose hq) else ⟨0,hk⟩
  have hs_sel (e : ↥E) : sel (assign e)=sample e := by
    have hpos : ∃ v : ↥E, assign v=assign e := ⟨e,rfl⟩
    have hEq : Classical.choose hpos = e := assign.injective (Classical.choose_spec hpos)
    change (if hq : ∃ e' : ↥E, assign e'=assign e then sample (Classical.choose hq) else ⟨0,hk⟩) = _
    rw [dif_pos hpos,hEq]
  refine ⟨⟨p,i,⟨0,hk⟩,sel⟩,fun e he => (S.mem_edge ..).mpr (Or.inr ?_)⟩
  refine ⟨assign ⟨e,he⟩,?_⟩
  change mark (e.val (assign ⟨e,he⟩).val (sel (assign ⟨e,he⟩))) 
  rw [hs_sel]
  have heq := hs (⟨e,he⟩ : ↥E)
  change e.val (assign ⟨e,he⟩).val (sample ⟨e,he⟩) = top at heq
  rw [heq]
  exact hMark

theorem incidence_common (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ)
    {t : ℕ} (hk : 0<k) (ht : 0<t) (top : β) (hMark : mark top)
    (hdata : ∀ i, data top i) (hm : ∀ p, ∑ b,m p b=k) (hTop : ∀ p, t≤m p top)
    (p : P) (i : I) (hmask : t≤(S.mask p i).card) :
    Bipartite.Common t (incidence (S.edge data mark m (k:=k))) := by
  exact ⟨fun E _ hE => S.edge_shore_common data mark m hk top hMark
      (fun p => ht.trans_le (hTop p)) p i hmask E hE,
    fun X _ hX => S.point_shore_common data mark m top hdata hm hTop X hX⟩

#print axioms edge_injective
#print axioms edge_transitive
#print axioms incidence_common
end
end OSP.Frankl.ReadScheme
