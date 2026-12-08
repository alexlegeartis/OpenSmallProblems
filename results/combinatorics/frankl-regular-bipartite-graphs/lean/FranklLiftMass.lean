import FranklHypergraph
import FranklWeights

open Finset
namespace OSP.Frankl.ReadScheme
noncomputable section

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β] [SemilatticeSup β]
variable (S : ReadScheme P I) {k : ℕ}

def output (data : β→I→Prop) (mark : β→Prop) (w : P→Fin k→β) :
    Finset (S.Coord k) := by
  classical exact univ.filter (S.Test data mark w)

@[simp] theorem mem_output (data : β→I→Prop) (mark : β→Prop)
    (w : P→Fin k→β) (o : S.Coord k) : o∈S.output data mark w ↔ S.Test data mark w o := by
  classical simp [output]

theorem output_sup (data : β→I→Prop) (mark : β→Prop)
    (hd : ∀ a b i, data (a⊔b) i↔data a i∨data b i)
    (hm : ∀ a b, mark (a⊔b)↔mark a∨mark b)
    (u v : P→Fin k→β) :
    S.output data mark (u⊔v)=S.output data mark u ∪ S.output data mark v := by
  ext o
  simp only [mem_output,mem_union]
  exact S.test_sup data mark hd hm u v o

theorem lift_nonempty_union (data : β→I→Prop) (mark : β→Prop)
    (hd : ∀ a b i, data (a⊔b) i↔data a i∨data b i)
    (hm : ∀ a b, mark (a⊔b)↔mark a∨mark b)
    (m : P→β→ℕ) (E : Finset (OutTape (k:=k) m)) (hE : E.Nonempty) :
    ∃ w : P→Fin k→β,
      S.output data mark w=unionOf (S.edge data mark m) E ∧
      ∀ v∈E, (v.val : P→Fin k→β)≤w := by
  classical
  induction E using Finset.induction_on with
  | empty => exact (hE.ne_empty rfl).elim
  | @insert e E hh ih =>
    by_cases hn : E.Nonempty
    · obtain ⟨w,hw,hdom⟩ := ih hn
      refine ⟨(e.val : P→Fin k→β)⊔w,?_ ,?_⟩
      · rw [S.output_sup data mark hd hm,hw]
        ext o
        simp only [mem_union,mem_output,mem_unionOf,mem_insert,exists_eq_or_imp,mem_edge]
      · intro v hv
        rcases mem_insert.mp hv with rfl|hv
        · exact le_sup_left
        · exact (hdom v hv).trans le_sup_right
    · rw [not_nonempty_iff_eq_empty.mp hn]
      refine ⟨e.val,?_,fun v hv => ?_⟩
      · ext o
        simp only [mem_output,mem_unionOf,insert_empty_eq,mem_singleton,exists_eq_left,mem_edge]
      · have h : v=e := mem_singleton.mp (by simpa using hv)
        exact h ▸ le_rfl

theorem closure_representative (data : β→I→Prop) (mark : β→Prop)
    (hd : ∀ a b i, data (a⊔b) i↔data a i∨data b i)
    (hm : ∀ a b, mark (a⊔b)↔mark a∨mark b)
    (m : P→β→ℕ) (q : P→β→ℚ)
    (hmon : ∀ p, Monotone (q p)) (hq : ∀ p b,0≤q p b)
    (base : ℚ) (hbase : ∀ w∈tapeTypes (k:=k) m,tapeWeight q w=base)
    (Z : Finset (S.Coord k)) (hZ : Z∈UnionClosure (S.edge data mark (k:=k) m))
    (hne : Z.Nonempty) :
    ∃ w : P→Fin k→β, S.output data mark w=Z ∧ base≤tapeWeight q w := by
  classical
  obtain ⟨E,rfl⟩ := mem_unionClosure.mp hZ
  have hE : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hne
    exact hne.ne_empty rfl
  obtain ⟨w,hw,hdom⟩ := S.lift_nonempty_union data mark hd hm m E hE
  obtain ⟨v,hv⟩ := hE
  refine ⟨w,hw,?_⟩
  rw [← hbase v.val v.prop]
  unfold tapeWeight wordWeight
  apply prod_le_prod
  · exact fun p _ => prod_nonneg fun j _ => hq p (v.val p j)
  · intro p _
    exact prod_le_prod (fun j _=>hq p (v.val p j))
      (fun j _=>hmon p (hdom v hv p j))

#print axioms closure_representative
end
end OSP.Frankl.ReadScheme
