import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace OSP.Seymour

open Finset

structure Multi (V E : Type) where
  left : E → V
  right : E → V

abbrev Shore (V : Type) := V → Bool

def crossing {V E : Type} (G : Multi V E) (S : Shore V) (e : E) : Bool :=
  S (G.left e) != S (G.right e)

def complement {V : Type} (S : Shore V) : Shore V := fun x => !(S x)

def delta {V : Type} (S T : Shore V) : Shore V := fun x => S x != T x

def cut {V E : Type} [Fintype E] (G : Multi V E) (w : E → ℕ) (S : Shore V) : ℕ :=
  ∑ e : E, if crossing G S e then w e else 0

def CutBalanced {V E : Type} [Fintype E] (G : Multi V E) (w : E → ℕ) : Prop :=
  ∀ S e, crossing G S e = true → 2*w e ≤ cut G w S

def merge {V : Type} [DecidableEq V] (p q : V) (v : V) : V :=
  if v=q then p else v

def collapse {V E : Type} [DecidableEq V] (G : Multi V E) (p q : V) : Multi V E :=
  ⟨merge p q ∘ G.left, merge p q ∘ G.right⟩

def connector {V E : Type} (G : Multi V E) (p q : V) : Multi V (Option E) :=
  ⟨fun e => e.elim p G.left, fun e => e.elim q G.right⟩

def connectorW {E : Type} (w : E → ℕ) (s : ℕ) : Option E → ℕ :=
  fun e => e.elim s w

lemma crossing_complement {V E : Type} (G : Multi V E) (S : Shore V) (e : E) :
    crossing G (complement S) e = crossing G S e := by
  unfold crossing complement
  cases S (G.left e) <;> cases S (G.right e) <;> rfl

lemma cut_complement {V E : Type} [Fintype E] (G : Multi V E) (w : E → ℕ) (S : Shore V) :
    cut G w (complement S) = cut G w S := by
  simp only [cut,crossing_complement]

lemma crossing_delta {V E : Type} (G : Multi V E) (S T : Shore V) (e : E) :
    crossing G (delta S T) e = (crossing G S e != crossing G T e) := by
  unfold crossing delta
  cases S (G.left e) <;> cases S (G.right e) <;>
    cases T (G.left e) <;> cases T (G.right e) <;> rfl

lemma cut_delta_le {V E : Type} [Fintype E] (G : Multi V E) (w : E → ℕ) (S T : Shore V) :
    cut G w (delta S T) ≤ cut G w S + cut G w T := by
  unfold cut
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [crossing_delta]
  cases crossing G S e <;> cases crossing G T e <;> simp

lemma collapse_cut_same {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) {p q : V} {S : Shore V} (h : S p=S q) :
    cut (collapse G p q) w S = cut G w S := by
  have hs (v : V) : S (merge p q v) = S v := by
    by_cases hv : v=q <;> simp [merge,hv,h]
  simp [cut,crossing,collapse,hs]

lemma crossing_collapse_same {V E : Type} [DecidableEq V]
    (G : Multi V E) {p q : V} {S : Shore V} (h : S p=S q) (e : E) :
    crossing (collapse G p q) S e = crossing G S e := by
  have hs (v : V) : S (merge p q v) = S v := by
    by_cases hv : v=q <;> simp [merge,hv,h]
  simp [crossing,collapse,hs]

lemma connector_cut {V E : Type} [Fintype E]
    (G : Multi V E) (w : E → ℕ) (s : ℕ) (p q : V) (S : Shore V) :
    cut (connector G p q) (connectorW w s) S =
      (if S p != S q then s else 0) + cut G w S := by
  classical
  unfold cut
  rw [Fintype.sum_option]
  rfl

lemma old_crossing_bound {V E : Type} [Fintype E]
    (G : Multi V E) (w : E → ℕ) {S : Shore V} {e : E}
    (h : crossing G S e = true) : w e ≤ cut G w S := by
  classical
  unfold cut
  have hle := Finset.single_le_sum (f := fun e => if crossing G S e then w e else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ e)
  simpa [h] using hle

/-- The exact weighted split at a minimum separating cut.  The original
labels are unchanged; new label none joins the split ports. -/
theorem split_cut_balanced {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (p q : V)
    (h0 : CutBalanced (collapse G p q) w)
    (T : Shore V) (hTp : T p=true) (hTq : T q=false)
    (hm : ∀ S : Shore V, S p=true → S q=false → cut G w T ≤ cut G w S) :
    CutBalanced (connector G p q) (connectorW w (cut G w T)) := by
  let s := cut G w T
  have hside (S : Shore V) (hs : S p=S q) (e : E)
      (he : crossing G S e = true) : 2*w e ≤ cut G w S := by
    have hb := h0 S e ((crossing_collapse_same G hs e).trans he)
    rwa [collapse_cut_same G w hs] at hb
  have oriented (S : Shore V) (hSp : S p=true) (hSq : S q=false) (e : E)
      (he : crossing G S e = true) : 2*w e ≤ s + cut G w S := by
    have hs : s ≤ cut G w S := hm S hSp hSq
    by_cases hT : crossing G T e = true
    · have hw : w e ≤ s := old_crossing_bound G w hT
      omega
    · have hfalse : crossing G T e = false := Bool.eq_false_of_not_eq_true hT
      have hports : delta S T p = delta S T q := by simp [delta,hSp,hSq,hTp,hTq]
      have hcross : crossing G (delta S T) e = true := by rw [crossing_delta,he,hfalse]; rfl
      have hD := hside (delta S T) hports e hcross
      have hu := cut_delta_le G w S T
      change cut G w (delta S T) ≤ cut G w S+s at hu
      omega
  intro S e he
  rw [connector_cut]
  cases e with
  | none =>
    change (S p != S q) = true at he
    rw [if_pos he]
    have hu : s ≤ cut G w S := by
      cases hSp : S p <;> cases hSq : S q
      · simp [hSp,hSq] at he
      · have h := hm (complement S) (by simp [complement,hSp]) (by simp [complement,hSq])
        simpa [cut_complement] using h
      · exact hm S hSp hSq
      · simp [hSp,hSq] at he
    change 2*s ≤ _
    omega
  | some e =>
    change crossing G S e = true at he
    change 2*w e ≤ _
    by_cases hs : S p=S q
    · have hh := hside S hs e he
      simpa [hs] using hh
    · have hn : (S p != S q) = true := by simpa using hs
      rw [if_pos hn]
      cases hSp : S p <;> cases hSq : S q
      · exact (hs (hSp.trans hSq.symm)).elim
      · have h := oriented (complement S) (by simp [complement,hSp]) (by simp [complement,hSq])
          e ((crossing_complement G S e).trans he)
        simpa [cut_complement] using h
      · exact oriented S hSp hSq e he
      · exact (hs (hSp.trans hSq.symm)).elim

#print axioms split_cut_balanced


/-- Existence of the minimizing oriented separating shore in a finite graph. -/
theorem cut_minimizer {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) {p q : V} (hpq : p≠q) :
    ∃ T : Shore V, T p=true ∧ T q=false ∧
      ∀ S : Shore V, S p=true → S q=false → cut G w T ≤ cut G w S := by
  classical
  let sep := (univ : Finset (Shore V)).filter (fun S => S p=true ∧ S q=false)
  let costs := sep.image (cut G w)
  have hx : (fun v => decide (v=p)) ∈ sep := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simp [Ne.symm hpq]⟩
  have hne : costs.Nonempty := ⟨_,mem_image_of_mem _ hx⟩
  obtain ⟨T,hT,hTe⟩ := mem_image.mp (Finset.min'_mem costs hne)
  have h := (mem_filter.mp hT).2
  refine ⟨T,h.1,h.2,?_⟩
  intro S hSp hSq
  apply hTe.le.trans
  exact Finset.min'_le costs _ (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hSp,hSq⟩,rfl⟩)

def halfDegree {V E : Type} [DecidableEq V] [Fintype E]
    (G : Multi V E) (w : E → ℕ) (p : V) : ℕ :=
  (∑ e : E, if G.left e=p then w e else 0) +
    ∑ e : E, if G.right e=p then w e else 0

def ShoreHalfDegree {V E : Type} [Fintype E]
    (G : Multi V E) (w : E → ℕ) (S : Shore V) : ℕ :=
  (∑ e : E, if S (G.left e) then w e else 0) +
    ∑ e : E, if S (G.right e) then w e else 0

def innerMass {V E : Type} [Fintype E] (G : Multi V E) (w : E → ℕ) (S : Shore V) : ℕ :=
  ∑ e : E, if S (G.left e) && S (G.right e) then w e else 0

theorem cut_parity_identity {V E : Type} [Fintype E]
    (G : Multi V E) (w : E → ℕ) (S : Shore V) :
    ShoreHalfDegree G w S = cut G w S + 2*innerMass G w S := by
  unfold ShoreHalfDegree cut innerMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold crossing
  cases S (G.left e) <;> cases S (G.right e) <;> simp [two_mul]

lemma selected_endpoint_sum {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (f : E → V) (w : E → ℕ) (S : Shore V) :
    (∑ e : E, if S (f e) then w e else 0) =
      ∑ v : V, if S v then (∑ e : E, if f e=v then w e else 0) else 0 := by
  classical
  rw [← Finset.sum_filter (s:=univ) (p:=fun v => S v=true),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_ite_eq]
  simp

lemma shore_as_degree_sum {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (S : Shore V) :
    ShoreHalfDegree G w S = ∑ v : V, if S v then halfDegree G w v else 0 := by
  unfold ShoreHalfDegree halfDegree
  rw [selected_endpoint_sum G.left w S,selected_endpoint_sum G.right w S,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases S v <;> simp

/-- A cycle is a connected 2-regular set of distinct labelled edges.
An edge with coincident endpoints counts twice. A digon has two labels. -/
def DegreeAt {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Multi V E) (A : Finset E) (v : V) : ℕ :=
  halfDegree G (fun e => if e∈A then 1 else 0) v

def Via {V E : Type} (G : Multi V E) (A : Finset E) (u v : V) : Prop :=
  ∃ e ∈ A, (G.left e=u ∧ G.right e=v) ∨ (G.left e=v ∧ G.right e=u)

def Circuit {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Multi V E) (A : Finset E) : Prop :=
  A.Nonempty ∧ (∀ v, DegreeAt G A v=0 ∨ DegreeAt G A v=2) ∧
  ∀ u v, 0<DegreeAt G A u → 0<DegreeAt G A v → Relation.ReflTransGen (Via G A) u v

def FaithfulCover {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Multi V E) (w : E → ℕ) : Prop :=
  ∃ n : ℕ, ∃ L : Fin n → Finset E, (∀ i, Circuit G (L i)) ∧
    ∀ e : E, ∑ i : Fin n, (if e∈L i then 1 else 0) = 2*w e

def RationalCircuitMix {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Multi V E) (w : E → ℕ) : Prop :=
  ∃ n : ℕ, ∃ L : Fin n → Finset E, ∃ coeff : Fin n → ℚ,
     (∀ i, Circuit G (L i)) ∧ (∀ i, 0≤coeff i) ∧
     ∀ e : E, ∑ i : Fin n, (if e∈L i then coeff i else 0) = (w e : ℚ)

def CircuitConeInput : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), CutBalanced G w → RationalCircuitMix G w

def Eulerian {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Multi V E) (A : Finset E) : Prop :=
  ∀ v, (DegreeAt G A v)%2=0

/-- The classical elementary decomposition of an undirected even
(edge-labelled) multigraph into disjoint circuits. -/
def CircuitDecompositionInput : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (A : Finset E), Eulerian G A →
    ∃ n : ℕ, ∃ L : Fin n → Finset E, (∀ i, Circuit G (L i)) ∧
      ∀ e : E, ∑ i : Fin n, (if e∈L i then 1 else 0) = (if e∈A then 1 else 0)

def GraphMorphism {V E W F : Type} (G : Multi V E) (H : Multi W F)
    (p : V → W) (f : E → Option F) : Prop :=
  (∀ e, f e = none → p (G.left e) = p (G.right e)) ∧
  ∀ e h, f e = some h → p (G.left e)=H.left h ∧ p (G.right e)=H.right h

/-- Collapsed labelled edge sets. The none-labels are suppressed and each
remaining label has at most one preimage in the cover transfer. -/
noncomputable def projectedEdges {E F : Type} [DecidableEq F]
    (f : E → Option F) (A : Finset E) : Finset F :=
  (A.image f).eraseNone

lemma mem_projectedEdges {E F : Type} [DecidableEq F]
    {f : E → Option F} {A : Finset E} {h : F} :
    h ∈ projectedEdges f A ↔ ∃ e ∈ A, f e = some h := by
  classical
  simp [projectedEdges,Finset.mem_image]


lemma cut_singleton_degree {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (x : V) :
    (cut G w (fun y => decide (y=x)))%2 = (halfDegree G w x)%2 := by
  have h := cut_parity_identity G w (fun y => decide (y=x))
  simp only [ShoreHalfDegree,decide_eq_true_eq] at h
  change halfDegree G w x = _ at h
  omega

lemma eulerian_iff_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (A : Finset E) :
    Eulerian G A ↔ ∀ S : Shore V, (cut G (fun e => if e∈A then 1 else 0) S)%2=0 := by
  constructor
  · intro h S
    let w := fun e => if e∈A then 1 else 0
    have he (v : V) : Even (if S v then halfDegree G w v else 0) := by
      cases S v
      · simp
      · change Even (DegreeAt G A v)
        exact Nat.even_iff.mpr (h v)
    have evenSum (A : Finset V) : Even (∑ v ∈ A, if S v then halfDegree G w v else 0) := by
      induction A using Finset.induction_on with
      | empty => simp
      | @insert v B hv hB => rw [sum_insert hv]; exact (he v).add hB
    have ht := evenSum univ
    have h := cut_parity_identity G w S
    rw [shore_as_degree_sum] at h
    have hh := Nat.even_iff.mp ht
    change (cut G w S)%2=0
    omega
  · intro h v
    exact (cut_singleton_degree G _ v).symm.trans (h _)

lemma cut_indicator_eq_card {V E : Type} [Fintype E] [DecidableEq E]
    (G : Multi V E) (A : Finset E) (S : Shore V) :
    cut G (fun e => if e∈A then 1 else 0) S = (A.filter (fun e => crossing G S e=true)).card := by
  classical
  unfold cut
  rw [Finset.card_filter]
  rw [← Finset.sum_subset (subset_univ A) (f:=fun e => if crossing G S e then if e∈A then 1 else 0 else 0)]
  · apply Finset.sum_congr rfl
    intro e he
    simp [he]
  · intro e _ he
    simp [he]

theorem projected_cut_eq {V E W F : Type} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]
    {G : Multi V E} {H : Multi W F} {p : V → W} {f : E → Option F}
    (hm : GraphMorphism G H p f)
    (hi : ∀ {e e' h}, f e=some h → f e'=some h → e=e')
    (A : Finset E) (S : Shore W) :
    cut H (fun e => if e∈projectedEdges f A then 1 else 0) S =
      cut G (fun e => if e∈A then 1 else 0) (S ∘ p) := by
  classical
  rw [cut_indicator_eq_card,cut_indicator_eq_card]
  let B := A.filter (fun e => crossing G (S ∘ p) e=true)
  let D := (projectedEdges f A).filter (fun e => crossing H S e=true)
  have hn (e) (he : e∈B) : f e ≠ none := by
    intro hh
    have h := (mem_filter.mp he).2
    have hp := hm.1 e hh
    simp [crossing,hp] at h
  have hfun (e : E) (he : e∈B) : ∃ h ∈ D, f e=some h := by
    cases hfe : f e with
    | none => exact (hn e he hfe).elim
    | some h =>
      refine ⟨h,mem_filter.mpr ⟨mem_projectedEdges.mpr ⟨e,(mem_filter.mp he).1,hfe⟩,?_⟩,rfl⟩
      have hp := hm.2 e h hfe
      simpa [crossing,Function.comp_def,hp.1,hp.2] using (mem_filter.mp he).2
  choose g hg hhg using hfun
  have hb : ∀ h∈D, ∃ (e : E) (he : e∈B), g e he = h := by
    intro h hd
    obtain ⟨e,heA,he⟩ := mem_projectedEdges.mp (mem_filter.mp hd).1
    have hp := hm.2 e h he
    have hc : e∈B := by
      apply mem_filter.mpr
      refine ⟨heA,?_⟩
      simpa [crossing,Function.comp_def,hp.1,hp.2] using (mem_filter.mp hd).2
    exact ⟨e,hc,Option.some.inj ((hhg e hc).symm.trans he)⟩
  exact (Finset.card_bij (fun e he => g e he) hg
    (fun e he e' he' hh => hi (hhg e he) ((hhg e' he').trans (congrArg some hh.symm))) hb).symm

theorem eulerian_project {V E W F : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    {G : Multi V E} {H : Multi W F} {p : V → W} {f : E → Option F}
    (hm : GraphMorphism G H p f)
    (hi : ∀ {e e' h}, f e=some h → f e'=some h → e=e')
    {A : Finset E} (hA : Eulerian G A) :
    Eulerian H (projectedEdges f A) := by
  apply (eulerian_iff_cut H _).mpr
  intro S
  rw [projected_cut_eq hm hi]
  exact (eulerian_iff_cut G A).mp hA (S ∘ p)

#print axioms eulerian_project

lemma circuit_eulerian {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) {A : Finset E} (hA : Circuit G A) : Eulerian G A := by
  intro v
  rcases hA.2.1 v with h|h <;> simp [h]

/-- Any faithful cover upstairs transfers after suppression of gadget labels
and identification of gadget vertices. Decomposition is applied to the
actual projected Eulerian edge sets, preserving each old edge exactly. -/
theorem project_faithful_cover (decompose : CircuitDecompositionInput)
    {V E W F : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    {G : Multi V E} {H : Multi W F} {p : V → W} {f : E → Option F}
    (hm : GraphMorphism G H p f)
    (hi : ∀ {e e' h}, f e=some h → f e'=some h → e=e')
    {w : E → ℕ} {z : F → ℕ} (label : ∀ h : F, ∃ e, f e=some h ∧ w e=z h)
    (cover : FaithfulCover G w) :
    FaithfulCover H z := by
  classical
  obtain ⟨n,L,hL,hcov⟩ := cover
  have hp (i : Fin n) : Eulerian H (projectedEdges f (L i)) :=
    eulerian_project hm hi (circuit_eulerian G (hL i))
  have hex (i : Fin n) := decompose W F H (projectedEdges f (L i)) (hp i)
  choose m J hJ heJ using hex
  let ι := Σ i : Fin n, Fin (m i)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι,(fun j => J (e.symm j).1 (e.symm j).2),
    (fun j => hJ (e.symm j).1 (e.symm j).2),?_⟩
  intro h
  obtain ⟨x,hx,hzx⟩ := label h
  have lab (i : Fin n) : h∈projectedEdges f (L i) ↔ x ∈ L i := by
    rw [mem_projectedEdges]
    constructor
    · rintro ⟨y,hy,hyf⟩
      rwa [hi hyf hx] at hy
    · exact fun hy => ⟨x,hy,hx⟩
  calc
    _ = ∑ ij : ι, (if h ∈ J ij.1 ij.2 then 1 else 0) := e.symm.sum_comp _
    _ = ∑ i : Fin n, ∑ j : Fin (m i), (if h∈J i j then 1 else 0) :=
      Fintype.sum_sigma _
    _ = ∑ i : Fin n, (if x∈L i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [heJ i,lab i]
    _ = _ := (hcov x).trans (congrArg (fun k : ℕ => 2*k) hzx)

#print axioms project_faithful_cover

theorem split_step (decompose : CircuitDecompositionInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) {p q : V} (hpq : p ≠ q)
    (h0 : CutBalanced (collapse G p q) w) :
    ∃ s : ℕ, CutBalanced (connector G p q) (connectorW w s) ∧
      (FaithfulCover (connector G p q) (connectorW w s) → FaithfulCover (collapse G p q) w) := by
  obtain ⟨T,hTp,hTq,hmin⟩ := cut_minimizer G w hpq
  refine ⟨cut G w T,split_cut_balanced G w p q h0 T hTp hTq hmin,?_⟩
  intro hc
  refine project_faithful_cover decompose
      (p:=merge p q) (f:=id) (G:=connector G p q) (H:=collapse G p q)
      (w:=connectorW w (cut G w T)) ?_ ?_ ?_ hc
  · constructor
    · rintro (e|e) he
      · simp [connector,merge,hpq]
      · simp at he
    · intro e h hh
      change e = some h at hh
      subst e
      exact ⟨rfl,rfl⟩
  · intro e e' h h₁ h₂
    exact h₁.trans h₂.symm
  · intro h; exact ⟨some h,rfl,rfl⟩
 
#print axioms split_step

def ParityWeighted {V E : Type} [Fintype E] [DecidableEq V] (G : Multi V E) (w : E → ℕ) : Prop :=
  ∀ v : V, (halfDegree G w v)%2=0

lemma collapsed_degree_other {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) {p q v : V} (hp : v≠p) (hq : v≠q) :
    halfDegree (collapse G p q) w v = halfDegree G w v := by
  have hm (a : V) : merge p q a=v ↔ a=v := by
    by_cases h : a=q <;> simp [merge,h,Ne.symm hp,Ne.symm hq]
  simp [halfDegree,collapse,hm]

lemma collapsed_degree_port {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) {p q : V} (hpq : p≠q) :
    halfDegree (collapse G p q) w p = halfDegree G w p + halfDegree G w q := by
  have hh (f : E → V) : (∑ e, if merge p q (f e)=p then w e else 0) =
      (∑ e, if f e=p then w e else 0)+(∑ e, if f e=q then w e else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hp : f e=p <;> by_cases hq : f e=q
    · exact (hpq (hp.symm.trans hq)).elim
    all_goals simp [merge,hp,hq,hpq,Ne.symm hpq]
  unfold halfDegree
  change ((∑ e : E, if merge p q (G.left e)=p then w e else 0) +
    ∑ e : E, if merge p q (G.right e)=p then w e else 0) = _
  rw [hh G.left,hh G.right]
  ac_rfl

lemma connector_degree {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (s : ℕ) (p q v : V) :
    halfDegree (connector G p q) (connectorW w s) v =
      halfDegree G w v+(if p=v then s else 0)+(if q=v then s else 0) := by
  unfold halfDegree
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [connector,connectorW,Option.elim]
  ac_rfl

lemma shore_deg_parity {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (S : Shore V) :
    (cut G w S)%2 = (∑ v : V, if S v then halfDegree G w v else 0)%2 := by
  have h := cut_parity_identity G w S
  rw [shore_as_degree_sum] at h
  omega

/-- Even half-degrees are preserved by every oriented minimum-cut split.
Indeed the proof needs only that the added edge has the parity of one
oriented separating cut. -/
theorem split_preserves_weighted_parity {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) {p q : V} (hpq : p≠q)
    (h0 : ParityWeighted (collapse G p q) w)
    (T : Shore V) (hp : T p=true) (hq : T q=false) :
    ParityWeighted (connector G p q) (connectorW w (cut G w T)) := by
  classical
  have he (v : V) (hvp : v≠p) (hvq : v≠q) : (halfDegree G w v)%2=0 := by
    have h := h0 v
    rw [collapsed_degree_other G w hvp hvq] at h
    exact h
  have hs := shore_deg_parity G w T
  let f := fun v => if T v then halfDegree G w v else 0
  change (cut G w T)%2 = (∑ v : V, f v)%2 at hs
  rw [← sum_erase_add _ _ (mem_univ p)] at hs
  have hf (A : Finset V) (hA : p∉A) : (∑ v ∈ A, f v)%2=0 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert v A hv hIH =>
      rw [sum_insert hv]
      have hvp : v≠p := fun h => hA (h ▸ mem_insert_self v A)
      have hm : p∉A := fun h => hA (mem_insert_of_mem h)
      have hb : (f v)%2=0 := by
        by_cases hvq : v=q
        · subst v
          simp [f,hq]
        · have hE := he v hvp hvq
          unfold f
          cases T v <;> simp [hE]
      have hI := hIH hm
      omega
  have hA := hf (univ.erase p) (notMem_erase p univ)
  have hs' : (cut G w T)%2 = (halfDegree G w p)%2 := by
    have ff : f p = halfDegree G w p := by simp [f,hp]
    rw [ff] at hs
    omega
  have hpq' := h0 p
  rw [collapsed_degree_port G w hpq] at hpq'
  intro v
  rw [connector_degree]
  by_cases hvp : v=p
  · subst v
    simp only [if_true,if_neg (Ne.symm hpq),add_zero]
    omega
  · by_cases hvq : v=q
    · subst v
      simp only [if_true,if_neg hpq,add_zero]
      omega
    · simpa [Ne.symm hvp,Ne.symm hvq] using he v hvp hvq

#print axioms split_preserves_weighted_parity
def TriangleAdmissible (a b c : ℕ) : Prop :=
  0<a ∧ 0<b ∧ 0<c ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b

/-- Result of the triangular pass rerouting, recorded by its integral internal
weights.  The integer-level equations record exactly the doubled totals for
the three possible passes through the port. -/
theorem triangle_port_weights {a b c : ℕ} (h : TriangleAdmissible a b c)
    (hcmin : c≤a ∧ c≤b) :
    ∃ A B C : ℕ,
      (if (a+b+c)%2 = 0 then
        2*A=a+b-c ∧ 2*B=a+c-b ∧ 2*C=b+c-a ∧
        A+B=a ∧ A+C=b ∧ B+C=c
      else
        2*A=a+b-c-1 ∧ 2*B=a+c-b+1 ∧ 2*C=b+c-a+1 ∧
        A+B=a ∧ A+C=b ∧ B+C=c+1 ∧
        0<B ∧ 0<C ∧ ((c=1 ∧ B=1 ∧ C=1) ∨ min B C<c)) := by
  rcases h with ⟨ha,hb,hc,haB,hbB,hcB⟩
  by_cases hp : (a+b+c)%2=0
  · refine ⟨(a+b-c)/2,(a+c-b)/2,(b+c-a)/2,?_⟩
    rw [if_pos hp]
    omega
  · refine ⟨(a+b-c-1)/2,(a+c-b+1)/2,(b+c-a+1)/2,?_⟩
    rw [if_neg hp]
    have he : (a+b+c)%2=1 := by omega
    have posA : 0<a+b-c := by omega
    have posB : 0<a+c-b := by omega
    have posC : 0<b+c-a := by omega
    have hA : 2*((a+b-c-1)/2)=a+b-c-1 := by omega
    have hB : 2*((a+c-b+1)/2)=a+c-b+1 := by omega
    have hC : 2*((b+c-a+1)/2)=b+c-a+1 := by omega
    refine ⟨hA,hB,hC,by omega,by omega,by omega,by omega,by omega,?_⟩
    by_cases hc1 : c=1
    · exact Or.inl ⟨hc1,by omega,by omega⟩
    · right
      rw [min_lt_iff]
      omega

#print axioms triangle_port_weights


/-- A finite nonnegative rational circuit mixture can allocate exactly a
prescribed pass mass, splitting any one coefficient if necessary. -/
theorem allocate_pass_mass {I : Type} [DecidableEq I] (S : Finset I)
    (a : I → ℚ) (ha : ∀ i∈S, 0≤a i) (x : ℚ)
    (hx : 0≤x) (hS : x ≤ ∑ i ∈ S, a i) :
    ∃ b : I → ℚ, (∀ i∈S, 0≤b i ∧ b i≤a i) ∧
      (∀ i∉S, b i=0) ∧ (∑ i ∈ S, b i)=x := by
  revert x
  induction S using Finset.induction_on with
  | empty =>
      intro x hx hS
      simp at hS
      refine ⟨fun _ => 0,by simp,by simp,?_⟩
      simpa using (le_antisymm hS hx).symm
  | @insert i T hi hIH =>
      intro x hx hsum
      let p := min x (a i)
      have hap : 0 ≤ a i := ha i (mem_insert_self _ _)
      have hp0 : 0≤p := le_min hx hap
      have hpal : p≤a i := min_le_right _ _
      have hpx : p≤x := min_le_left _ _
      have haT : ∀ j∈T, 0≤a j := fun j hj => ha j (mem_insert_of_mem hj)
      rw [sum_insert hi] at hsum
      have hx' : 0≤x-p := sub_nonneg.mpr hpx
      have htot0 : 0 ≤ ∑ j ∈ T, a j := sum_nonneg haT
      have hbound : x-p ≤ ∑ j ∈ T, a j := by
        rcases le_total x (a i) with h|h
        · simp [p,min_eq_left h,htot0]
        · rw [show p=a i from min_eq_right h]
          linarith
      obtain ⟨b,hb,hzero,hs⟩ := hIH haT (x-p) hx' hbound
      let B := fun j => if j=i then p else b j
      have hBT : ∀ j∈T, B j=b j := by
        intro j hj
        have hh : j≠i := fun h => hi (h ▸ hj)
        simp [B,hh]
      refine ⟨B,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa [B] using And.intro hp0 hpal
        · simpa [hBT j hj] using hb j hj
      · intro j hj
        have hji : j≠i := fun he => hj (he.symm ▸ mem_insert_self i T)
        have hjT : j∉T := fun hh => hj (mem_insert_of_mem hh)
        simp [B,hji,hzero j hjT]
      · rw [sum_insert hi, show B i=p by simp [B], sum_congr rfl hBT, hs]
        ring

#print axioms allocate_pass_mass

def relabelVertices {V E W : Type} (G : Multi V E) (f : V → W) : Multi W E :=
  ⟨f ∘ G.left, f ∘ G.right⟩

lemma cut_relabel {V E W : Type} [Fintype E] (G : Multi V E) (w : E → ℕ)
    (f : V → W) (S : Shore W) :
    cut (relabelVertices G f) w S = cut G w (S ∘ f) := rfl

lemma balanced_relabel {V E W : Type} [Fintype E] (G : Multi V E) (w : E → ℕ)
    (f : V → W) (h : CutBalanced G w) :
    CutBalanced (relabelVertices G f) w := fun S e he => h (S ∘ f) e he

def moved {V E : Type} [DecidableEq V] [DecidableEq E]
    (v : V) (A : Finset E) (e : E) (x : V) : Option V :=
  if x=v ∧ e∈A then none else some x

def redistributed {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (A : Finset E) : Multi (Option V) E :=
  ⟨fun e => moved v A e (G.left e),fun e => moved v A e (G.right e)⟩

lemma moved_collapse {V E : Type} [DecidableEq V] [DecidableEq E]
    (v : V) (A : Finset E) (e : E) (x : V) :
    merge (some v) none (moved v A e x) = some x := by
  by_cases hx : x=v
  · subst x
    by_cases he : e∈A <;> simp [moved,merge,he]
  · simp [moved,merge,hx]

lemma collapse_redistributed {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (A : Finset E) :
    collapse (redistributed G v A) (some v) none = relabelVertices G some := by
  unfold collapse relabelVertices
  congr 1
  · funext e
    exact moved_collapse _ _ _ _
  · funext e
    exact moved_collapse _ _ _ _


lemma parity_relabel_some {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (h : ParityWeighted G w) :
    ParityWeighted (relabelVertices G some) w := by
  rintro (v|v)
  · simp [halfDegree,relabelVertices]
  · simpa [halfDegree,relabelVertices] using h v

/-- Real choice of old labels to move, retaining the actual original vertex
type below the projection. Can be used with a two-element incident choice. -/
theorem weighted_vertex_split (decompose : CircuitDecompositionInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (A : Finset E) (h : CutBalanced G w) :
    let H := connector (redistributed G v A) (some v) none
    ∃ s, CutBalanced H (connectorW w s) ∧
      (ParityWeighted G w → ParityWeighted H (connectorW w s)) ∧
      (FaithfulCover H (connectorW w s) → FaithfulCover G w) := by
  dsimp only
  let G' := redistributed G v A
  have hb : CutBalanced (collapse G' (some v) none) w := by
    change CutBalanced (collapse (redistributed G v A) (some v) none) w
    rw [collapse_redistributed]
    exact balanced_relabel _ _ _ h
  obtain ⟨T,hTp,hTq,hmin⟩ := cut_minimizer G' w (Option.some_ne_none v)
  let s := cut G' w T
  have hbalance := split_cut_balanced G' w (some v) none hb T hTp hTq hmin
  have hπ (hE : ParityWeighted G w) : ParityWeighted (collapse G' (some v) none) w := by
    change ParityWeighted (collapse (redistributed G v A) (some v) none) w
    rw [collapse_redistributed]
    exact parity_relabel_some G w hE
  refine ⟨s,hbalance,fun he => split_preserves_weighted_parity G' w (Option.some_ne_none _) (hπ he) T hTp hTq,?_⟩
  intro hC
  have hC' : FaithfulCover (collapse G' (some v) none) w := by
    refine project_faithful_cover decompose (p:=merge (some v) none) (f:=id)
      (G:=connector G' (some v) none) (H:=collapse G' (some v) none)
      (w:=connectorW w s) ?_ ?_ ?_ hC
    · constructor
      · intro e he
        change e = none at he
        subst e
        simp [connector,merge]
      · intro e h hh
        change e = some h at hh
        subst e
        exact ⟨rfl,rfl⟩
    · intro e e' f h₁ h₂
      exact h₁.trans h₂.symm
    · intro h; exact ⟨some h,rfl,rfl⟩
  change FaithfulCover (collapse (redistributed G v A) (some v) none) w at hC'
  rw [collapse_redistributed] at hC'
  refine project_faithful_cover decompose (p:=fun x => x.getD v) (f:=some)
    (G:=relabelVertices G some) (H:=G) (w:=w) ?_ ?_ ?_ hC'
  · constructor
    · intro e he; exact (Option.some_ne_none _ he).elim
    · intro e e' he
      have hf := Option.some.inj he
      subst e'
      exact ⟨rfl,rfl⟩
  · intro e e' h he he'
    exact Option.some.inj (he.trans he'.symm)
  · intro e; exact ⟨e,rfl,rfl⟩

#print axioms weighted_vertex_split

def activeDegree {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) : ℕ :=
  halfDegree G (fun e => if 0<w e then 1 else 0) v

def degreeExcess {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) : ℕ :=
  ∑ v : V, (activeDegree G w v - 3)

noncomputable def incidentActive {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) : Finset E :=
  univ.filter (fun e => 0<w e ∧ (G.left e=v ∨ G.right e=v))

def LooplessActive {V E : Type} (G : Multi V E) (w : E → ℕ) : Prop :=
  ∀ e, 0<w e → G.left e≠G.right e

lemma activeDegree_card {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (h : LooplessActive G w) (v : V) :
    activeDegree G w v = (incidentActive G w v).card := by
  classical
  unfold activeDegree halfDegree incidentActive
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hw : 0<w e <;> by_cases hl : G.left e=v <;> by_cases hr : G.right e=v
  · exact (h e hw (hl.trans hr.symm)).elim
  all_goals simp [hw,hl,hr]

lemma loopless_connector {V E : Type} (G : Multi V E) (w : E → ℕ) {p q : V}
    (hpq : p≠q) (s : ℕ) (h : LooplessActive G w) :
    LooplessActive (connector G p q) (connectorW w s) := by
  rintro (e|e) he
  · exact hpq
  · exact h e he

lemma moved_getD {V E : Type} [DecidableEq V] [DecidableEq E] (v : V) (A : Finset E)
    (e : E) (x : V) :
    (moved v A e x).getD v=x := by
  by_cases h : x=v ∧ e∈A
  · simpa [moved,h] using h.1.symm
  · simp [moved,h]

lemma loopless_redistributed {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (A : Finset E) (h : LooplessActive G w) :
    LooplessActive (redistributed G v A) w := by
  intro e he heq
  have hc := congrArg (fun x : Option V => x.getD v) heq
  exact h e he (by simp [redistributed,moved_getD] at hc; exact hc)

lemma incident_redistributed_none {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (A : Finset E) :
    incidentActive (redistributed G v A) w none = incidentActive G w v ∩ A := by
  classical
  ext e
  by_cases he : e∈A <;> by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
    simp [incidentActive,redistributed,moved,he,hl,hr]

lemma incident_redistributed_old {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (A : Finset E) (x : V) :
    incidentActive (redistributed G v A) w (some x) =
      if x=v then (incidentActive G w x)\A else incidentActive G w x := by
  classical
  ext e
  by_cases hx : x=v
  · subst x
    by_cases he : e∈A <;> by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
      simp [incidentActive,redistributed,moved,he,hl,hr]
  · by_cases he : e∈A <;> by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
      simp [incidentActive,redistributed,moved,he,hl,hr,hx,Ne.symm hx]

lemma activeDegree_connector {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (s : ℕ) (p q v : V) :
    activeDegree (connector G p q) (connectorW w s) v =
      activeDegree G w v + (if p=v then (if 0<s then 1 else 0) else 0) +
      (if q=v then (if 0<s then 1 else 0) else 0) := by
  unfold activeDegree
  have hh : (fun e : Option E => if 0 < connectorW w s e then 1 else 0) =
    connectorW (fun e => if 0<w e then 1 else 0) (if 0<s then 1 else 0) := by
    funext e
    cases e <;> rfl
  rw [hh,connector_degree]

theorem redistribution_decreases_excess {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (A : Finset E) (s : ℕ)
    (hG : LooplessActive G w) (hA : A ⊆ incidentActive G w v)
    (hcard : A.card=2) (hd : 4≤activeDegree G w v) :
    degreeExcess (connector (redistributed G v A) (some v) none) (connectorW w s) <
      degreeExcess G w := by
  classical
  let B := redistributed G v A
  let H := connector B (some v) none
  let t := connectorW w s
  have hB := loopless_redistributed G w v A hG
  have hnone : activeDegree H t none ≤ 3 := by
    change activeDegree (connector B (some v) none) (connectorW w s) none ≤ 3
    rw [activeDegree_connector,activeDegree_card B w hB]
    change (incidentActive (redistributed G v A) w none).card+_+_≤_
    rw [incident_redistributed_none,inter_eq_right.mpr hA,hcard]
    by_cases hs : 0<s <;> simp [hs]
  have hold (x : V) : activeDegree H t (some x) =
      if x=v then activeDegree G w x-2+(if 0<s then 1 else 0) else activeDegree G w x := by
    change activeDegree (connector B (some v) none) (connectorW w s) (some x) = _
    rw [activeDegree_connector,activeDegree_card B w hB]
    change (incidentActive (redistributed G v A) w (some x)).card+_+_ = _
    rw [incident_redistributed_old]
    by_cases hx : x=v
    · subst x
      simp only [if_true,reduceCtorEq,if_false,add_zero]
      rw [card_sdiff_of_subset hA,hcard,← activeDegree_card G w hG]
    · simp [hx,Ne.symm hx,← activeDegree_card G w hG]
  change (∑ x : Option V, (activeDegree H t x-3)) < degreeExcess G w
  rw [Fintype.sum_option,Nat.sub_eq_zero_of_le hnone,zero_add]
  unfold degreeExcess
  rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ _ (mem_univ v)]
  have hrest : (∑ x ∈ univ.erase v, (activeDegree H t (some x)-3)) =
      ∑ x ∈ univ.erase v, (activeDegree G w x-3) := by
    apply sum_congr rfl
    intro x hx
    rw [hold x,if_neg (mem_erase.mp hx).1]
  rw [hrest,hold v,if_pos rfl]
  by_cases hs : 0<s <;> simp only [hs,if_true,if_false] <;> omega

#print axioms redistribution_decreases_excess

def SubcubicActive {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) : Prop :=
  ∀ v : V, activeDegree G w v ≤ 3

def SubcubicReduction {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) : Prop :=
  ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W) (_ : DecidableEq F),
    ∃ (H : Multi W F) (t : F → ℕ),
      LooplessActive H t ∧ CutBalanced H t ∧ SubcubicActive H t ∧
      (ParityWeighted G w → ParityWeighted H t) ∧
      (FaithfulCover H t → FaithfulCover G w)

/-- Full terminating minimum-cut reduction to subcubic loopless graphs;
weights zero do not count towards degree and can be discarded. -/
theorem reduce_to_subcubic (decompose : CircuitDecompositionInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (hL : LooplessActive G w) (hB : CutBalanced G w) :
    SubcubicReduction G w := by
  classical
  have aux (n : ℕ) : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E],
      ∀ (G : Multi V E) (w : E → ℕ), degreeExcess G w = n →
      LooplessActive G w → CutBalanced G w → SubcubicReduction G w := by
    induction n using Nat.strong_induction_on with
    | h n hIH =>
      intro V E fiV fiE deV deE G w hdeg hL hB
      by_cases hD : SubcubicActive G w
      · exact ⟨V,E,fiV,fiE,deV,deE,G,w,hL,hB,hD,id,id⟩
      · have hb : ∃ v, 4≤activeDegree G w v := by
          by_contra! hn
          exact hD (fun v => by have := hn v; omega)
        obtain ⟨v,hv⟩ := hb
        have hcard : 2 ≤ (incidentActive G w v).card := by
          rw [← activeDegree_card G w hL]
          omega
        obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq hcard
        obtain ⟨s,hs,hp,hproj⟩ := weighted_vertex_split decompose G w v A hB
        let H := connector (redistributed G v A) (some v) none
        let t := connectorW w s
        have hHL : LooplessActive H t :=
          loopless_connector _ w (Option.some_ne_none _) _ (loopless_redistributed G w v A hL)
        have hg := redistribution_decreases_excess G w v A s hL hA ha hv
        rw [hdeg] at hg
        obtain ⟨W,F,fiW,fiF,deW,deF,J,r,hJL,hJB,hD',hp',hf⟩ :=
          hIH (degreeExcess H t) hg (Option V) (Option E) H t rfl hHL hs
        exact ⟨W,F,fiW,fiF,deW,deF,J,r,hJL,hJB,hD',hp' ∘ hp,hproj ∘ hf⟩
  exact aux _ V E G w rfl hL hB

#print axioms reduce_to_subcubic


def RationalEvenMix {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Multi V E) (w : E → ℕ) : Prop :=
  ∃ n : ℕ, ∃ L : Fin n → Finset E, ∃ coeff : Fin n → ℚ,
    (∀ i, Eulerian G (L i)) ∧ (∀ i, 0≤coeff i) ∧
    ∀ e : E, ∑ i : Fin n, (if e∈L i then coeff i else 0) = (w e : ℚ)

theorem balanced_from_even_mix {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Multi V E} {w : E → ℕ}
    (hw : RationalEvenMix G w) : CutBalanced G w := by
  obtain ⟨n,L,coeff,hL,hcoeff,hcounts⟩ := hw
  intro S e he
  let wL := fun i : Fin n => fun g : E => if g∈L i then 1 else 0
  have heven (i : Fin n) : cut G (wL i) S % 2=0 :=
    (eulerian_iff_cut G (L i)).mp (hL i) S
  have hbound (i : Fin n) : 2*(wL i e) ≤ cut G (wL i) S := by
    have h₁ := old_crossing_bound G (wL i) he
    have h₂ := heven i
    by_cases hh : e∈L i
    · rw [show wL i e=1 by simp [wL,hh]] at h₁ ⊢
      omega
    · simp [wL,hh]
  have hK : ((cut G w S:ℕ):ℚ) = ∑ i : Fin n, coeff i * (cut G (wL i) S : ℚ) := by
    unfold cut
    push_cast
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    cases hg : crossing G S g
    · simp
    · simp only [if_true]
      rw [← hcounts g]
      apply sum_congr rfl
      intro i _
      by_cases hi : g∈L i <;> simp [wL,hi]
  have hLHS : (2:ℚ)*w e = ∑ i : Fin n, coeff i*(2*(wL i e : ℚ)) := by
    rw [← hcounts e, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : e∈L i <;> simp [wL,hi,mul_comm]
  have hle : (2:ℚ)*w e ≤ (cut G w S : ℚ) := by
    rw [hK,hLHS]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbound i) (hcoeff i)
  exact_mod_cast hle

#print axioms balanced_from_even_mix


def portNumber {E : Type} [DecidableEq E] (p : Fin 3 ↪ E) (e : E) : Fin 3 :=
  if e=p 0 then 0 else if e=p 1 then 1 else 2

lemma portNumber_hit {E : Type} [DecidableEq E] (p : Fin 3 ↪ E) (i : Fin 3) :
    portNumber p (p i) = i := by
  fin_cases i <;> simp [portNumber,p.injective.eq_iff]

def triL (i : Fin 3) : Fin 3 := if i=2 then 1 else 0
def triR (i : Fin 3) : Fin 3 := if i=0 then 1 else 2

def portLift {V E : Type} [DecidableEq V] [DecidableEq E]
    (v : V) (p : Fin 3 ↪ E) (e : E) (x : V) : V ⊕ Fin 3 :=
  if x=v then .inr (portNumber p e) else .inl x

def triangleGraph {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) : Multi (V ⊕ Fin 3) (E ⊕ Fin 3) :=
  ⟨Sum.elim (fun e => portLift v p e (G.left e)) (Sum.inr ∘ triL),
    Sum.elim (fun e => portLift v p e (G.right e)) (Sum.inr ∘ triR)⟩

def collapsePorts {V : Type} (v : V) : V ⊕ Fin 3 → V :=
  Sum.elim id (fun _ => v)

def retainOld {E : Type} : E ⊕ Fin 3 → Option E :=
  Sum.elim some (fun _ => none)

lemma triangle_morphism {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) :
    GraphMorphism (triangleGraph G v p) G (collapsePorts v) retainOld := by
  constructor
  · rintro (e|i) he
    · simp [retainOld] at he
    · rfl
  · rintro (e|i) f he
    · have h : e=f := Option.some.inj he
      subst f
      constructor <;> change collapsePorts v (portLift v p e _) = _ <;>
        unfold portLift <;> split <;> simp_all [collapsePorts]
    · simp [retainOld] at he

def triWeights {E : Type} (w : E → ℕ) (a : Fin 3 → ℕ) : E ⊕ Fin 3 → ℕ :=
  Sum.elim w a

theorem triangle_cover_projects (decompose : CircuitDecompositionInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (a : Fin 3 → ℕ)
    (h : FaithfulCover (triangleGraph G v p) (triWeights w a)) : FaithfulCover G w := by
  refine project_faithful_cover decompose (triangle_morphism G v p) ?_ ?_ h
  · rintro (e|i) (f|j) k he hf <;> simp [retainOld] at he hf
    simp [he,hf]
  · exact fun e => ⟨Sum.inl e,rfl,rfl⟩

/-- Exact data of a genuine cubic positive vertex and its labelled ports.
Other incident labels may be present but have zero weight. -/
def CubicPorts {V E : Type} [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) (p : Fin 3 ↪ E) : Prop :=
  (∀ i, 0<w (p i) ∧ (G.left (p i)=v ∨ G.right (p i)=v)) ∧
    ∀ e, 0<w e → (G.left e=v ∨ G.right e=v) → ∃ i, p i=e

def triangleInnerDegree (T : Finset (Fin 3)) (i : Fin 3) : ℕ :=
  (∑ j ∈ T, if triL j = i then 1 else 0) +
    ∑ j ∈ T, if triR j = i then 1 else 0

noncomputable def liftedEdges {E : Type} (A : Finset E) (T : Finset (Fin 3)) :
    Finset (E ⊕ Fin 3) := by
  classical
  exact A.map Function.Embedding.inl ∪ T.map Function.Embedding.inr

lemma mem_lifted_left {E : Type} {A : Finset E} {T : Finset (Fin 3)} {e : E} :
    Sum.inl e ∈ liftedEdges A T ↔ e∈A := by
  classical
  rw [liftedEdges,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨x,hx,hxe⟩ := mem_map.mp h
      change Sum.inl x=Sum.inl e at hxe
      exact Sum.inl.inj hxe ▸ hx
    · obtain ⟨x,_,hxe⟩ := mem_map.mp h
      change Sum.inr x = Sum.inl e at hxe
      cases hxe
  · exact fun h => Or.inl (mem_map.mpr ⟨_,h,rfl⟩)

lemma mem_lifted_right {E : Type} {A : Finset E} {T : Finset (Fin 3)} {j : Fin 3} :
    Sum.inr j ∈ liftedEdges A T ↔ j∈T := by
  classical
  rw [liftedEdges,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨x,_,hxe⟩ := mem_map.mp h
      change Sum.inl x = Sum.inr j at hxe
      cases hxe
    · obtain ⟨x,hx,hxe⟩ := mem_map.mp h
      change Sum.inr x=Sum.inr j at hxe
      exact Sum.inr.inj hxe ▸ hx
  · exact fun h => Or.inr (mem_map.mpr ⟨_,h,rfl⟩)

#print axioms triangle_cover_projects

def TriangleInner (a : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
 (∑ j : Fin 3, if triL j=i then a j else 0) + ∑ j : Fin 3, if triR j=i then a j else 0

lemma lifted_halfDegree_old {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (a : Fin 3 → ℕ) (x : V) :
    halfDegree (triangleGraph G v p) (triWeights w a) (.inl x) =
      if x=v then 0 else halfDegree G w x := by
  unfold halfDegree
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [triangleGraph,triWeights]
  by_cases hx : x=v
  · subst x
    have hh (e : E) (y : V) : portLift v p e y ≠ Sum.inl v := by
      by_cases h : y=v <;> simp [portLift,h]
    simp [hh]
  · have hh (e : E) (y : V) : portLift v p e y = Sum.inl x ↔ y=x := by
      by_cases h : y=v <;> simp [portLift,h,Ne.symm hx]
    simp [hx,hh]

lemma lifted_halfDegree_port {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (a : Fin 3 → ℕ) (i : Fin 3)
    (hL : LooplessActive G w)
    (hp : ∀ i, G.left (p i)=v ∨ G.right (p i)=v)
    (hS : ∀ e, 0<w e → (G.left e=v ∨ G.right e=v) → ∃ i, p i=e) :
    halfDegree (triangleGraph G v p) (triWeights w a) (.inr i) = w (p i)+TriangleInner a i := by
  have aux (f : E → V)
      (hf : ∀ e, f e=v → G.left e=v ∨ G.right e=v) :
      (∑ e : E, if portLift v p e (f e)=Sum.inr i then w e else 0) =
      if f (p i)=v then w (p i) else 0 := by
    classical
    calc
      _ = ∑ e : E, if e=p i then (if f (p i)=v then w (p i) else 0) else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases he : e=p i
        · subst e
          simp [portLift,portNumber_hit]
        · by_cases hw : w e=0
          · simp [hw,he]
          · have hne : portLift v p e (f e) ≠ Sum.inr i := by
              intro hh
              have hv : f e=v := by
                by_contra h
                simp [portLift,h] at hh
              obtain ⟨j,hj⟩ := hS e (Nat.pos_of_ne_zero hw) (hf e hv)
              subst e
              have hj' : j=i := by simpa [portLift,hv,portNumber_hit] using hh
              exact he (congrArg p hj')
            simp [he,hne]
      _ = _ := by simp
  have hext : ((if G.left (p i)=v then w (p i) else 0)+(if G.right (p i)=v then w (p i) else 0))
      = w (p i) := by
    by_cases hw : w (p i)=0
    · simp [hw]
    · rcases hp i with hl|hr
      · have h : G.right (p i)≠v := fun he => hL _ (Nat.pos_of_ne_zero hw) (hl.trans he.symm)
        simp [hl,h]
      · have h : G.left (p i)≠v := fun he => hL _ (Nat.pos_of_ne_zero hw) (he.trans hr.symm)
        simp [hr,h]
  unfold halfDegree TriangleInner
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ e : E, if portLift v p e (G.left e)=Sum.inr i then w e else 0) +
    ∑ j : Fin 3, if Sum.inr (α := V) (triL j)=Sum.inr i then a j else 0) +
    ((∑ e : E, if portLift v p e (G.right e)=Sum.inr i then w e else 0) +
    ∑ j : Fin 3, if Sum.inr (α := V) (triR j)=Sum.inr i then a j else 0) = _
  rw [aux G.left (fun _ h => Or.inl h),aux G.right (fun _ h => Or.inr h)]
  simp only [Sum.inr.injEq]
  omega

#print axioms lifted_halfDegree_port

lemma cubic_port_sum {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ)
    (hL : LooplessActive G w)
    (hp : ∀ i, G.left (p i)=v ∨ G.right (p i)=v)
    (hS : ∀ e, 0<w e → (G.left e=v ∨ G.right e=v) → ∃ i, p i=e) :
    halfDegree G w v = w (p 0)+w (p 1)+w (p 2) := by
  classical
  unfold halfDegree
  rw [← sum_add_distrib]
  calc
    _ = ∑ e : E, if e ∈ ((univ : Finset (Fin 3)).map p) then w e else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases h : w e=0
      · simp [h]
      · have he : e ∈ ((univ : Finset (Fin 3)).map p) ↔ (G.left e=v ∨ G.right e=v) := by
          constructor
          · intro ht
            obtain ⟨i,_,hi⟩ := mem_map.mp ht
            exact hi ▸ hp i
          · intro hh
            obtain ⟨i,hi⟩ := hS e (Nat.pos_of_ne_zero h) hh
            exact mem_map.mpr ⟨i,mem_univ _,hi⟩
        simp only [he]
        by_cases hl : G.left e=v <;> by_cases hr : G.right e=v
        · exact (hL e (Nat.pos_of_ne_zero h) (hl.trans hr.symm)).elim
        all_goals simp [hl,hr]
    _ = ∑ e ∈ (univ : Finset (Fin 3)).map p, w e := by
      rw [← sum_filter]
      congr 1
      ext e
      simp
    _ = _ := by rw [Finset.sum_map,Fin.sum_univ_three]

#print axioms cubic_port_sum

def directRoute (b : Fin 3 → Bool) : Finset (Fin 3) :=
  if b 0 && b 1 then {0}
  else if b 0 && b 2 then {1}
  else if b 1 && b 2 then {2}
  else ∅

def route (long : Bool) (b : Fin 3 → Bool) : Finset (Fin 3) :=
  if long && b 0 && b 1 then {1,2} else directRoute b

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem route_even_kernel :
    ∀ (b : Fin 3 → Bool) (d : Bool), (bit (b 0)+bit (b 1)+bit (b 2))%2=0 →
      ∀ i : Fin 3, (bit (b i)+triangleInnerDegree (route d b) i)%2=0 := by
  decide

theorem route_counts_kernel :
    ∀ (b : Fin 3 → Bool), (bit (b 0)+bit (b 1)+bit (b 2))%2=0 →
      bit (b 0) = (if (0:Fin 3)∈directRoute b then 1 else 0) +
                   (if (1:Fin 3)∈directRoute b then 1 else 0) ∧
      bit (b 1) = (if (0:Fin 3)∈directRoute b then 1 else 0) +
                   (if (2:Fin 3)∈directRoute b then 1 else 0) ∧
      bit (b 2) = (if (1:Fin 3)∈directRoute b then 1 else 0) +
                   (if (2:Fin 3)∈directRoute b then 1 else 0) := by
  decide

lemma lifted_weight_indicator {E : Type} [DecidableEq E]
    (A : Finset E) (T : Finset (Fin 3)) :
    (fun e : E ⊕ Fin 3 => if e ∈ liftedEdges A T then 1 else 0) =
      triWeights (fun e => if e∈A then 1 else 0) (fun i => if i∈T then 1 else 0) := by
  funext e
  rcases e with e|i
  · change (if Sum.inl e∈liftedEdges A T then 1 else 0)=(if e∈A then 1 else 0)
    simp only [mem_lifted_left]
  · change (if Sum.inr i∈liftedEdges A T then 1 else 0)=(if i∈T then 1 else 0)
    simp only [mem_lifted_right]

lemma tri_inner_indicator {T : Finset (Fin 3)} (i : Fin 3) :
    TriangleInner (fun j => if j∈T then 1 else 0) i = triangleInnerDegree T i := by
  revert T i
  decide

theorem triangle_lift_eulerian {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ)
    (hL : LooplessActive G w) (hPorts : CubicPorts G w v p)
    (A : Finset E) (hA : Eulerian G A) (hs : ∀ e∈A, 0<w e) (d : Bool) :
    Eulerian (triangleGraph G v p) (liftedEdges A (route d (fun i => decide (p i∈A)))) := by
  let u := fun e => if e∈A then 1 else 0
  let b := fun i => decide (p i∈A)
  let T := route d b
  have hb (i : Fin 3) : bit (b i)=u (p i) := by simp [bit,b,u]
  have hLoop : LooplessActive G u := fun e epos => hL e (hs e (by
    by_contra he; simp [u,he] at epos))
  have hAct (e) (he : 0<u e) (hi : G.left e=v ∨ G.right e=v) : ∃ i, p i=e :=
    hPorts.2 e (hs e (by by_contra hn; simp [u,hn] at he)) hi
  have hs' := cubic_port_sum G v p u hLoop (fun i => (hPorts.1 i).2) hAct
  have hev : (bit (b 0)+bit (b 1)+bit (b 2))%2=0 := by
    rw [hb,hb,hb,← hs']
    exact hA v
  intro x
  change (halfDegree (triangleGraph G v p) (fun e => if e∈liftedEdges A T then 1 else 0) x)%2 = 0
  rw [lifted_weight_indicator]
  rcases x with x|i
  · rw [lifted_halfDegree_old]
    by_cases hx : x=v
    · simp [hx]
    · rw [if_neg hx]
      exact hA x
  · rw [lifted_halfDegree_port G v p u _ i hLoop (fun i => (hPorts.1 i).2) hAct, tri_inner_indicator,← hb]
    exact route_even_kernel b d hev i

#print axioms triangle_lift_eulerian

lemma port_balance_of_mix {I : Type} [Fintype I] (b : I → Fin 3 → Bool)
    (cost : I → ℚ) (k : Fin 3)
    (he : ∀ i, (bit (b i 0)+bit (b i 1)+bit (b i 2))%2=0) :
    (∑ i : I, if b i k then cost i else 0) =
      (if k=2 then 0 else ∑ i : I, if (0:Fin 3)∈directRoute (b i) then cost i else 0) +
      (if k=1 then 0 else ∑ i : I, if (1:Fin 3)∈directRoute (b i) then cost i else 0) +
      (if k=0 then 0 else ∑ i : I, if (2:Fin 3)∈directRoute (b i) then cost i else 0) := by
  classical
  have aux (i : I) : (if b i k then cost i else 0) =
      (if k=2 then 0 else if (0:Fin 3)∈directRoute (b i) then cost i else 0) +
      (if k=1 then 0 else if (1:Fin 3)∈directRoute (b i) then cost i else 0) +
      (if k=0 then 0 else if (2:Fin 3)∈directRoute (b i) then cost i else 0) := by
    have h := route_counts_kernel (b i) (he i)
    have cv (p : Prop) [Decidable p] : ((if p then (1:ℕ) else 0):ℚ)*cost i =
        if p then cost i else 0 := by by_cases h : p <;> simp [h]
    fin_cases k
    · have hh := congrArg (fun x : ℕ => (x:ℚ)*cost i) h.1
      simpa [bit,Nat.cast_add,add_mul,cv] using hh
    · have hh := congrArg (fun x : ℕ => (x:ℚ)*cost i) h.2.1
      simpa [bit,Nat.cast_add,add_mul,cv] using hh
    · have hh := congrArg (fun x : ℕ => (x:ℚ)*cost i) h.2.2
      simpa [bit,Nat.cast_add,add_mul,cv] using hh
  simp_rw [aux,sum_add_distrib]
  split_ifs <;> simp

lemma reroute_effect (b : Fin 3 → Bool) (j : Fin 3)
    (c d : ℚ) (hd : ¬(b 0=true ∧ b 1=true) → d=0) :
    (if j∈route false b then c-d else 0)+(if j∈route true b then d else 0) =
    (if j∈directRoute b then c else 0)+(if j=0 then -d else d) := by
  by_cases h : b 0=true ∧ b 1=true
  · fin_cases j <;> simp [route,directRoute,h.1,h.2] <;> ring
  · rw [hd h]
    simp [route,show (b 0 && b 1)=false from by
      cases h₀ : b 0 <;> cases h₁ : b 1 <;> simp_all]

#print axioms port_balance_of_mix

theorem actual_triangle_replacement (cone : CircuitConeInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ)
    (hPorts : CubicPorts G w v p) (hLoop : LooplessActive G w)
    (hB : CutBalanced G w) (hcmin : w (p 2)≤w (p 0) ∧ w (p 2)≤w (p 1)) :
    ∃ A B C : ℕ,
      let a := w (p 0)
      let b := w (p 1)
      let c := w (p 2)
      let W : Fin 3 → ℕ := ![A,B,C]
      CutBalanced (triangleGraph G v p) (triWeights w W) ∧
      A+B=a ∧ A+C=b ∧
      if (a+b+c)%2=0 then B+C=c
        else B+C=c+1 ∧ 0<B ∧ 0<C ∧ ((c=1 ∧ B=1 ∧ C=1) ∨ min B C<c) := by
  classical
  obtain ⟨n,L₀,d,hL₀,hd,hcount₀⟩ := cone V E G w hB
  let L : Fin n → Finset E := fun i => if d i=0 then ∅ else L₀ i
  have hL (i : Fin n) : Eulerian G (L i) := by
    by_cases h : d i=0
    · intro v
      simp [L,h,DegreeAt,halfDegree]
    · simpa [L,h] using circuit_eulerian G (hL₀ i)
  have hcount (e : E) : (∑ i : Fin n, if e∈L i then d i else 0) = (w e:ℚ) := by
    rw [← hcount₀ e]
    apply sum_congr rfl
    intro i _
    by_cases h : d i=0 <;> simp [L,h]
  have hsupport (i : Fin n) (e : E) (he : e∈L i) : 0<w e := by
    have hpos : 0<d i := lt_of_le_of_ne (hd i) (by
      intro h
      simp [L,←h] at he)
    have hh := Finset.single_le_sum (f:=fun j => if e∈L j then d j else 0)
       (fun j _ => by split <;> simp [hd]) (mem_univ i)
    rw [hcount,if_pos he] at hh
    exact_mod_cast hpos.trans_le hh
  let bits : Fin n → Fin 3 → Bool := fun i j => decide (p j∈L i)
  have evenBits (i : Fin n) : (bit (bits i 0)+bit (bits i 1)+bit (bits i 2))%2=0 := by
    let z := fun e => if e∈L i then (1:ℕ) else 0
    have hz (e : E) (h : 0<z e) : 0<w e := hsupport i e (by by_contra hh; simp [z,hh] at h)
    have hsum := cubic_port_sum G v p z (fun e he => hLoop e (hz e he))
       (fun j => (hPorts.1 j).2) (fun e he => hPorts.2 e (hz e he))
    have hv := hL i v
    change halfDegree G z v % 2=0 at hv
    rw [hsum] at hv
    simpa [z,bits,bit] using hv
  let R : Fin 3 → ℚ :=
    fun j => ∑ i : Fin n, if j∈directRoute (bits i) then d i else 0
  have hr (j : Fin 3) : 0≤R j := sum_nonneg (fun i _ => by split <;> simp [hd])
  let a := w (p 0)
  let b := w (p 1)
  let c := w (p 2)
  have hout (j : Fin 3) : (∑ i : Fin n, if bits i j then d i else 0) = (w (p j):ℚ) := by
    simpa [bits] using hcount (p j)
  have ha : (a:ℚ) = R 0+R 1 := by
    have h := port_balance_of_mix bits d 0 evenBits
    rw [hout] at h
    simpa [a,R] using h
  have hb : (b:ℚ) = R 0+R 2 := by
    have h := port_balance_of_mix bits d 1 evenBits
    rw [hout] at h
    simpa [b,R] using h
  have hc : (c:ℚ) = R 1+R 2 := by
    have h := port_balance_of_mix bits d 2 evenBits
    rw [hout] at h
    simpa [c,R] using h
  have had : TriangleAdmissible a b c := by
    refine ⟨(hPorts.1 0).1,(hPorts.1 1).1,(hPorts.1 2).1,?_⟩
    constructor
    · exact_mod_cast (show (a:ℚ)≤(b:ℚ)+c by linarith [hr 2])
    constructor
    · exact_mod_cast (show (b:ℚ)≤(a:ℚ)+c by linarith [hr 1])
    · exact_mod_cast (show (c:ℚ)≤(a:ℚ)+b by linarith [hr 0])
  obtain ⟨A,B,C,hABC⟩ := triangle_port_weights had hcmin
  let D : ℚ := if (a+b+c)%2=0 then 0 else 1/2
  have hD0 : 0≤D := by unfold D; split <;> norm_num
  have hD : D≤R 0 := by
    by_cases he : (a+b+c)%2=0
    · simpa [D,he] using hr 0
    · have hN : c+1≤a+b := by
        have h := had.2.2.2.2.2
        omega
      have hx : (c:ℚ)+1≤(a:ℚ)+b := by exact_mod_cast hN
      unfold D
      rw [if_neg he]
      linarith
  have hW : (A:ℚ)=R 0-D ∧ (B:ℚ)=R 1+D ∧ (C:ℚ)=R 2+D := by
    by_cases he : (a+b+c)%2=0
    · rw [if_pos he] at hABC
      refine ⟨?_,?_,?_⟩
      · have hN : 2*A+c=a+b := by omega
        have hQ : (2:ℚ)*A+c=(a:ℚ)+b := by exact_mod_cast hN
        dsimp [D]
        rw [if_pos he]
        linarith
      · have hN : 2*B+b=a+c := by omega
        have hQ : (2:ℚ)*B+b=(a:ℚ)+c := by exact_mod_cast hN
        dsimp [D]
        rw [if_pos he]
        linarith
      · have hN : 2*C+a=b+c := by omega
        have hQ : (2:ℚ)*C+a=(b:ℚ)+c := by exact_mod_cast hN
        dsimp [D]
        rw [if_pos he]
        linarith
    · rw [if_neg he] at hABC
      refine ⟨?_,?_,?_⟩
      · have hN : 2*A+c+1=a+b := by omega
        have hQ : (2:ℚ)*A+c+1=(a:ℚ)+b := by exact_mod_cast hN
        dsimp [D]
        rw [if_neg he]
        linarith
      · have hN : 2*B+b=a+c+1 := by omega
        have hQ : (2:ℚ)*B+b=(a:ℚ)+c+1 := by exact_mod_cast hN
        dsimp [D]
        rw [if_neg he]
        linarith
      · have hN : 2*C+a=b+c+1 := by omega
        have hQ : (2:ℚ)*C+a=(b:ℚ)+c+1 := by exact_mod_cast hN
        dsimp [D]
        rw [if_neg he]
        linarith
  let S := (univ : Finset (Fin n)).filter (fun i => (bits i 0=true ∧ bits i 1=true))
  have hSum : R 0=∑ i ∈ S, d i := by
    rw [sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases h₀ : bits i 0 <;> cases h₁ : bits i 1 <;> cases h₂ : bits i 2 <;>
      simp [directRoute,h₀,h₁,h₂]
  obtain ⟨q,hqi,hqo,hqs⟩ := allocate_pass_mass S d (fun i _ => hd i) D hD0 (hSum ▸ hD)
  have hqnon (i : Fin n) : 0≤q i ∧ q i≤d i := by
    by_cases hi : i∈S
    · exact hqi i hi
    · rw [hqo i hi]
      exact ⟨le_rfl,hd i⟩
  have hqsum : ∑ i : Fin n, q i = D := by
    rw [← hqs]
    symm
    exact sum_subset (subset_univ _) (fun i _ hi => hqo i hi)
  let ι := Fin n ⊕ Fin n
  let j : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Q : ι → Finset (E ⊕ Fin 3) := Sum.elim
    (fun i => liftedEdges (L i) (route false (bits i)))
    (fun i => liftedEdges (L i) (route true (bits i)))
  let coeff : ι → ℚ := Sum.elim (fun i => d i-q i) q
  let W : Fin 3 → ℕ := ![A,B,C]
  have hM : RationalEvenMix (triangleGraph G v p) (triWeights w W) := by
    refine ⟨Fintype.card ι,Q ∘ j.symm,coeff ∘ j.symm,?_,?_,?_⟩
    · intro i
      cases hj : j.symm i with
      | inl k =>
        simpa only [Function.comp_apply,hj,Q,Sum.elim_inl,bits] using
          triangle_lift_eulerian G v p w hLoop hPorts (L k) (hL k) (hsupport k) false
      | inr k =>
        simpa only [Function.comp_apply,hj,Q,Sum.elim_inr,bits] using
          triangle_lift_eulerian G v p w hLoop hPorts (L k) (hL k) (hsupport k) true
    · intro i
      cases hj : j.symm i with
      | inl k => simpa only [Function.comp_apply,hj,coeff,Sum.elim_inl] using sub_nonneg.mpr (hqnon k).2
      | inr k => simpa only [Function.comp_apply,hj,coeff,Sum.elim_inr] using (hqnon k).1
    · intro e
      have reindex : (∑ i : Fin (Fintype.card ι), if e∈(Q ∘ j.symm) i then (coeff ∘ j.symm) i else 0) =
          ∑ x : ι, if e∈Q x then coeff x else 0 := by
        exact j.symm.sum_comp (fun x : ι => if e∈Q x then coeff x else 0)
      rw [reindex,Fintype.sum_sum_type,← sum_add_distrib]
      rcases e with e|e
      · change (∑ x : Fin n,
          ((if Sum.inl e∈Q (.inl x) then coeff (.inl x) else 0)+(if Sum.inl e∈Q (.inr x) then coeff (.inr x) else 0))) = (w e:ℚ)
        rw [← hcount e]
        apply sum_congr rfl
        intro i _
        simp only [Q,coeff,Sum.elim_inl,Sum.elim_inr,mem_lifted_left]
        by_cases h : e∈L i <;> simp [h]
      · have hh : (∑ i : Fin n,
            ((if Sum.inr e∈Q (.inl i) then coeff (.inl i) else 0)+
            (if Sum.inr e∈Q (.inr i) then coeff (.inr i) else 0))) =
            R e + (if e=0 then -D else D) := by
          have ht (i : Fin n) : (if Sum.inr e∈Q (.inl i) then coeff (.inl i) else 0)+
              (if Sum.inr e∈Q (.inr i) then coeff (.inr i) else 0) =
              (if e∈directRoute (bits i) then d i else 0)+(if e=0 then -(q i) else q i) := by
            simp only [Q,coeff,Sum.elim_inl,Sum.elim_inr,mem_lifted_right]
            apply reroute_effect (bits i) e (d i) (q i)
            intro h
            apply hqo i
            simpa [S] using h
          simp_rw [ht,sum_add_distrib]
          by_cases h : e=0 <;> simp [h,R,hqsum]
        rw [hh]
        change R e+(if e=0 then -D else D) = (W e:ℚ)
        fin_cases e <;> simp [W,hW.1,hW.2.1,hW.2.2,sub_eq_add_neg]
  refine ⟨A,B,C,balanced_from_even_mix hM,?_⟩
  by_cases he : (a+b+c)%2=0
  · rw [if_pos he] at hABC
    rw [if_pos he]
    exact ⟨hABC.2.2.2.1,hABC.2.2.2.2.1,hABC.2.2.2.2.2⟩
  · rw [if_neg he] at hABC
    rw [if_neg he]
    exact ⟨hABC.2.2.2.1,hABC.2.2.2.2.1,hABC.2.2.2.2.2⟩

#print axioms actual_triangle_replacement

lemma triangleInner_0 (W : Fin 3 → ℕ) : TriangleInner W 0 = W 0+W 1 := by
  have h01 : (0:Fin 3)≠1 := by decide
  have h02 : (0:Fin 3)≠2 := by decide
  have h12 : (1:Fin 3)≠2 := by decide
  simp [TriangleInner,Fin.sum_univ_three,triL,triR,h01,h02,h12,
    Ne.symm h01,Ne.symm h02,Ne.symm h12,add_comm]
lemma triangleInner_1 (W : Fin 3 → ℕ) : TriangleInner W 1 = W 0+W 2 := by
  have h01 : (0:Fin 3)≠1 := by decide
  have h02 : (0:Fin 3)≠2 := by decide
  have h12 : (1:Fin 3)≠2 := by decide
  simp [TriangleInner,Fin.sum_univ_three,triL,triR,h01,h02,h12,
    Ne.symm h01,Ne.symm h02,Ne.symm h12,add_comm]
lemma triangleInner_2 (W : Fin 3 → ℕ) : TriangleInner W 2 = W 1+W 2 := by
  have h01 : (0:Fin 3)≠1 := by decide
  have h02 : (0:Fin 3)≠2 := by decide
  have h12 : (1:Fin 3)≠2 := by decide
  simp [TriangleInner,Fin.sum_univ_three,triL,triR,h01,h02,h12,
    Ne.symm h01,Ne.symm h02,Ne.symm h12,add_comm]

theorem triangle_preserves_parity_and_subcubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ)
    (hPorts : CubicPorts G w v p) (hLoop : LooplessActive G w)
    (X Y Z : ℕ) (hX : X+Y=w (p 0)) (hY : X+Z=w (p 1)) :
    let W : Fin 3 → ℕ := ![X,Y,Z]
    let H := triangleGraph G v p
    let u := triWeights w W
    (SubcubicActive G w → SubcubicActive H u) ∧
    ((ParityWeighted G w ∧ Y+Z=w (p 2)) → ParityWeighted H u) := by
  dsimp only
  let W : Fin 3 → ℕ := ![X,Y,Z]
  let H := triangleGraph G v p
  let u := triWeights w W
  have hp (i) := (hPorts.1 i).2
  constructor
  · intro hG x
    let a := fun e => if 0<w e then (1:ℕ) else 0
    let b := fun i => if 0<W i then (1:ℕ) else 0
    have hu : (fun e : E ⊕ Fin 3 => if 0<u e then (1:ℕ) else 0) = triWeights a b := by
      funext e
      rcases e with e|i <;> rfl
    have han (e) (he : 0<a e) : 0<w e := by by_contra hh; simp [a,hh] at he
    have haL : LooplessActive G a := fun e he => hLoop e (han e he)
    have haS e he := hPorts.2 e (han e he)
    change halfDegree H (fun e => if 0<u e then 1 else 0) x ≤ 3
    rw [hu]
    rcases x with x|i
    · rw [lifted_halfDegree_old]
      by_cases hx : x=v
      · simp [hx]
      · rw [if_neg hx]
        exact hG x
    · rw [lifted_halfDegree_port G v p a b i haL hp haS]
      have haa : a (p i)=1 := by simp [a,(hPorts.1 i).1]
      have hbb (k : Fin 3) : b k ≤ 1 := by unfold b; split <;> omega
      rw [haa]
      fin_cases i
      · change 1 + TriangleInner b 0 ≤ 3
        rw [triangleInner_0]
        linarith [hbb 0,hbb 1]
      · change 1 + TriangleInner b 1 ≤ 3
        rw [triangleInner_1]
        linarith [hbb 0,hbb 2]
      · change 1 + TriangleInner b 2 ≤ 3
        rw [triangleInner_2]
        linarith [hbb 1,hbb 2]
  · rintro ⟨hG,hZ⟩ x
    change (halfDegree H u x)%2=0
    rcases x with x|i
    · rw [lifted_halfDegree_old]
      by_cases hx : x=v
      · simp [hx]
      · rw [if_neg hx]
        exact hG x
    · rw [lifted_halfDegree_port G v p w W i hLoop hp hPorts.2]
      fin_cases i
      · change (w (p 0)+TriangleInner W 0)%2=0
        rw [triangleInner_0]
        change (w (p 0)+(X+Y))%2=0
        omega
      · change (w (p 1)+TriangleInner W 1)%2=0
        rw [triangleInner_1]
        change (w (p 1)+(X+Z))%2=0
        omega
      · change (w (p 2)+TriangleInner W 2)%2=0
        rw [triangleInner_2]
        change (w (p 2)+(Y+Z))%2=0
        omega

#print axioms triangle_preserves_parity_and_subcubic

theorem minimum_cubic_ports {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (hL : LooplessActive G w)
    (hd : activeDegree G w v=3) :
    ∃ p : Fin 3 ↪ E, CubicPorts G w v p ∧
      ∀ e, 0<w e → (G.left e=v ∨ G.right e=v) → w (p 2) ≤ w e := by
  classical
  let S := incidentActive G w v
  have hs : S.card=3 := (activeDegree_card G w hL v).symm.trans hd
  have hSne : S.Nonempty := card_pos.mp (by omega)
  have hI : (S.image w).Nonempty := hSne.image w
  obtain ⟨e,he,hee⟩ := mem_image.mp (min'_mem (S.image w) hI)
  let ef : ↥S ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using hs)
  let f : Fin 3 ≃ ↥S := (Equiv.swap 2 (ef ⟨e,he⟩)).trans ef.symm
  let p : Fin 3 ↪ E := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hpe : p 2=e := by simp [p,f]
  have sm (e : E) : e∈S ↔ (0<w e ∧ (G.left e=v ∨ G.right e=v)) := by
    simp [S,incidentActive]
  refine ⟨p,⟨fun i => (sm _).mp ((f i).property),?_⟩,?_⟩
  · intro g hwp he₂
    let k : ↥S := ⟨g,(sm g).mpr ⟨hwp,he₂⟩⟩
    exact ⟨f.symm k,congrArg Subtype.val (f.apply_symm_apply k)⟩
  · intro g hwp hg
    rw [hpe,hee]
    exact min'_le _ _ (mem_image_of_mem _ ((sm _).mpr ⟨hwp,hg⟩))

#print axioms minimum_cubic_ports

def TightAt {V E : Type} [Fintype E] [DecidableEq V] (G : Multi V E) (w : E → ℕ) (v : V) : Prop :=
  ∃ e, 0<w e ∧ (G.left e=v ∨ G.right e=v) ∧ 2*w e=halfDegree G w v

def UnitAt {V E : Type} (G : Multi V E) (w : E → ℕ) (v : V) : Prop :=
  ∀ e, 0<w e → (G.left e=v ∨ G.right e=v) → w e=1

def GoodAt {V E : Type} [Fintype E] [DecidableEq V] (G : Multi V E) (w : E → ℕ) (v : V) : Prop :=
  activeDegree G w v ≠ 3 ∨ TightAt G w v ∨ UnitAt G w v

noncomputable def unresolvedFee {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) : ℕ := by
  classical
  let W := (incidentActive G w v).image w
  exact if ¬GoodAt G w v then if h : W.Nonempty then W.min' h else 0 else 0

lemma unresolvedFee_eq_min {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V)
    (h : ¬GoodAt G w v) (e : E)
    (he : 0<w e ∧ (G.left e=v ∨ G.right e=v))
    (hm : ∀ f, 0<w f → (G.left f=v ∨ G.right f=v) → w e≤w f) :
    unresolvedFee G w v = w e := by
  classical
  let W := (incidentActive G w v).image w
  have eW : w e∈W := mem_image.mpr ⟨e,by simpa [incidentActive] using he,rfl⟩
  have hW : W.Nonempty := ⟨_,eW⟩
  unfold unresolvedFee
  rw [if_pos h]
  change (if h : W.Nonempty then W.min' h else 0)=_
  rw [dif_pos hW]
  apply le_antisymm (min'_le W _ eW)
  apply le_min'
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  have hf' : 0<w f ∧ (G.left f=v ∨ G.right f=v) := by simpa [incidentActive] using hf
  exact hm f hf'.1 hf'.2

lemma unresolvedFee_le_incidence {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) (e : E)
    (he : 0<w e ∧ (G.left e=v ∨ G.right e=v)) :
    unresolvedFee G w v ≤ w e := by
  classical
  let W := (incidentActive G w v).image w
  have eW : w e∈W := mem_image.mpr ⟨e,by simpa [incidentActive] using he,rfl⟩
  have hW : W.Nonempty := ⟨_,eW⟩
  unfold unresolvedFee
  split
  · change (if h : W.Nonempty then W.min' h else 0)≤_
    rw [dif_pos hW]
    exact min'_le W _ eW
  · exact Nat.zero_le _


theorem parity_cubic_good_is_tight {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (v : V) (hL : LooplessActive G w)
    (hE : ParityWeighted G w) (hd : activeDegree G w v=3) (hg : GoodAt G w v) :
    TightAt G w v := by
  rcases hg with h|h|h
  · exact (h hd).elim
  · exact h
  · exfalso
    obtain ⟨p,hp,_⟩ := minimum_cubic_ports G w v hL hd
    have hh := cubic_port_sum G v p w hL (fun i => (hp.1 i).2) hp.2
    have p01 (i : Fin 3) := h (p i) (hp.1 i).1 (hp.1 i).2
    have hv := hE v
    rw [hh,p01 0,p01 1,p01 2] at hv
    omega

#print axioms unresolvedFee_eq_min
#print axioms parity_cubic_good_is_tight

lemma triLeft_old_eq {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) {x : V} (hx : x≠v) (e : E) :
    (triangleGraph G v p).left (.inl e) = Sum.inl x ↔ G.left e=x := by
  change portLift v p e (G.left e)=Sum.inl x ↔ G.left e=x
  by_cases h : G.left e=v <;> simp [portLift,h,Ne.symm hx]

lemma triRight_old_eq {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) {x : V} (hx : x≠v) (e : E) :
    (triangleGraph G v p).right (.inl e) = Sum.inl x ↔ G.right e=x := by
  change portLift v p e (G.right e)=Sum.inl x ↔ G.right e=x
  by_cases h : G.right e=v <;> simp [portLift,h,Ne.symm hx]

lemma tri_loopless {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (W : Fin 3 → ℕ)
    (hL : LooplessActive G w) : LooplessActive (triangleGraph G v p) (triWeights w W) := by
  rintro (e|j) he
  · intro hh
    have h := (triangle_morphism G v p).2 (.inl e) e rfl
    exact hL e he (h.1.symm.trans ((congrArg (collapsePorts v) hh).trans h.2))
  · intro h
    have hn : ∀ j : Fin 3, triL j≠triR j := by decide
    exact hn j (Sum.inr.inj h)

lemma tri_active_degree_old {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (W : Fin 3 → ℕ) (x : V) :
    activeDegree (triangleGraph G v p) (triWeights w W) (.inl x) =
      if x=v then 0 else activeDegree G w x := by
  unfold activeDegree
  have eq : (fun e : E ⊕ Fin 3 => if 0<triWeights w W e then (1:ℕ) else 0) =
      triWeights (fun e => if 0<w e then 1 else 0) (fun j => if 0<W j then 1 else 0) := by
    funext e; cases e <;> rfl
  rw [eq,lifted_halfDegree_old]

lemma tri_old_good_iff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (W : Fin 3 → ℕ)
    (x : V) (hx : x≠v) :
    GoodAt (triangleGraph G v p) (triWeights w W) (.inl x) ↔ GoodAt G w x := by
  let H := triangleGraph G v p
  let u := triWeights w W
  have hAct : activeDegree H u (.inl x)=activeDegree G w x :=
    (tri_active_degree_old G v p w W x).trans (if_neg hx)
  have hDeg : halfDegree H u (.inl x)=halfDegree G w x :=
    (lifted_halfDegree_old G v p w W x).trans (if_neg hx)
  have hInc (e : E) : (H.left (.inl e)=Sum.inl x ∨ H.right (.inl e)=Sum.inl x) ↔
      (G.left e=x ∨ G.right e=x) := or_congr (triLeft_old_eq G v p hx e) (triRight_old_eq G v p hx e)
  have hN (i : Fin 3) : ¬(H.left (.inr i)=Sum.inl x ∨ H.right (.inr i)=Sum.inl x) := by
    change ¬(Sum.inr (triL i)=Sum.inl x ∨ Sum.inr (triR i)=Sum.inl x)
    simp
  have hT : TightAt H u (.inl x) ↔ TightAt G w x := by
    constructor
    · rintro ⟨e|i,he,hi,hEq⟩
      · exact ⟨e,he,(hInc e).mp hi,hEq.trans hDeg⟩
      · exact (hN i hi).elim
    · rintro ⟨e,he,hi,hEq⟩
      exact ⟨.inl e,he,(hInc e).mpr hi,hEq.trans hDeg.symm⟩
  have hU : UnitAt H u (.inl x) ↔ UnitAt G w x := by
    constructor
    · intro h e he hi
      exact h (.inl e) he ((hInc e).mpr hi)
    · intro h
      rintro (e|i) he hi
      · exact h e he ((hInc e).mp hi)
      · exact (hN i hi).elim
  change (activeDegree H u (.inl x) ≠ 3 ∨ TightAt H u (.inl x) ∨ UnitAt H u (.inl x)) ↔
    (activeDegree G w x ≠ 3 ∨ TightAt G w x ∨ UnitAt G w x)
  rw [hAct,hT,hU]

lemma tri_old_fee {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (W : Fin 3 → ℕ)
    (x : V) (hx : x≠v) :
    unresolvedFee (triangleGraph G v p) (triWeights w W) (.inl x) = unresolvedFee G w x := by
  classical
  let H := triangleGraph G v p
  let u := triWeights w W
  have hW : (incidentActive H u (.inl x)).image u = (incidentActive G w x).image w := by
    ext t
    simp only [mem_image]
    constructor
    · rintro ⟨e|j,he,rfl⟩
      · have hh : 0<w e ∧ (H.left (.inl e)=Sum.inl x ∨ H.right (.inl e)=Sum.inl x) := by
          simpa [incidentActive,u,triWeights] using he
        refine ⟨e,?_,rfl⟩
        have hit : G.left e=x ∨ G.right e=x :=
          (or_congr (triLeft_old_eq G v p hx e) (triRight_old_eq G v p hx e)).mp hh.2
        simpa [incidentActive] using And.intro hh.1 hit
      · have hh : H.left (.inr j)=Sum.inl x ∨ H.right (.inr j)=Sum.inl x := by
          exact (show 0<u (.inr j) ∧ _ from by simpa [incidentActive] using he).2
        change Sum.inr (triL j)=Sum.inl x ∨ Sum.inr (triR j)=Sum.inl x at hh
        simp at hh
    · rintro ⟨e,he,rfl⟩
      refine ⟨.inl e,?_,rfl⟩
      have hh : 0<w e ∧ (G.left e=x ∨ G.right e=x) := by simpa [incidentActive] using he
      have ht : 0<u (.inl e) ∧ (H.left (.inl e)=Sum.inl x ∨ H.right (.inl e)=Sum.inl x) := by
        exact ⟨hh.1,(or_congr (triLeft_old_eq G v p hx e) (triRight_old_eq G v p hx e)).mpr hh.2⟩
      simpa [incidentActive] using ht
  let fee : Prop → Finset ℕ → ℕ := fun P W => if ¬P then if h : W.Nonempty then W.min' h else 0 else 0
  change fee (GoodAt H u (.inl x)) ((incidentActive H u (.inl x)).image u) = fee (GoodAt G w x) ((incidentActive G w x).image w)
  have he : GoodAt H u (.inl x) = GoodAt G w x := propext (tri_old_good_iff G v p w W x hx)
  rw [he,hW]

#print axioms tri_old_fee

lemma tri_external_port {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ) (hP : CubicPorts G w v p)
    (e : E) (i : Fin 3) (he : 0<w e) :
    ((triangleGraph G v p).left (.inl e)=Sum.inr i ∨
      (triangleGraph G v p).right (.inl e)=Sum.inr i) ↔ e=p i := by
  change (portLift v p e (G.left e)=Sum.inr i ∨ portLift v p e (G.right e)=Sum.inr i) ↔ _
  have eqn (x : V) : portLift v p e x=Sum.inr i ↔ x=v ∧ portNumber p e=i := by
    by_cases h : x=v <;> simp [portLift,h]
  rw [eqn,eqn]
  constructor
  · intro h
    have hv : G.left e=v ∨ G.right e=v := h.imp And.left And.left
    have hp : portNumber p e=i := h.elim And.right And.right
    obtain ⟨k,hk⟩ := hP.2 e he hv
    subst e
    rw [portNumber_hit] at hp
    exact congrArg p hp
  · intro h; subst e
    rw [portNumber_hit]
    simpa using (hP.1 i).2

lemma internal_at_two (j : Fin 3) : (triL j=2 ∨ triR j=2) ↔ j=1 ∨ j=2 := by
  revert j
  decide

theorem triangle_unresolved_fees {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (v : V) (p : Fin 3 ↪ E) (w : E → ℕ)
    (hP : CubicPorts G w v p) (hLoop : LooplessActive G w)
    (X Y Z : ℕ) (hx : X+Y=w (p 0)) (hy : X+Z=w (p 1))
    (hv : ¬ GoodAt G w v)
    (hmin : ∀ e, 0<w e → (G.left e=v ∨ G.right e=v) → w (p 2)≤w e)
    (hz : Y+Z=w (p 2) ∨
      (Y+Z=w (p 2)+1 ∧ 0<Y ∧ 0<Z ∧
        ((w (p 2)=1 ∧ Y=1 ∧ Z=1) ∨ min Y Z<w (p 2)))) :
    let H := triangleGraph G v p
    let u := triWeights w (![X,Y,Z] : Fin 3 → ℕ)
    (∑ x : V ⊕ Fin 3, unresolvedFee H u x) < ∑ x : V, unresolvedFee G w x := by
  classical
  dsimp only
  let W : Fin 3 → ℕ := ![X,Y,Z]
  let H := triangleGraph G v p
  let u := triWeights w W
  have hFee : unresolvedFee G w v = w (p 2) :=
    unresolvedFee_eq_min G w v hv _ (hP.1 _) hmin
  have hFee0 (x : V ⊕ Fin 3) (h : GoodAt H u x) : unresolvedFee H u x=0 := by
    unfold unresolvedFee
    rw [if_neg (not_not_intro h)]
  have hPdeg (i : Fin 3) : halfDegree H u (.inr i)=w (p i)+TriangleInner W i :=
    lifted_halfDegree_port G v p w W i hLoop (fun j => (hP.1 j).2) hP.2
  have hT (i : Fin 3) (h : 2*w (p i)=halfDegree H u (.inr i)) :
      TightAt H u (.inr i) := by
    refine ⟨.inl (p i),(hP.1 i).1,?_,h⟩
    exact (tri_external_port G v p w hP _ i (hP.1 i).1).mpr rfl
  have h0 : unresolvedFee H u (.inr 0)=0 := by
    apply hFee0
    refine Or.inr (Or.inl (hT 0 ?_))
    rw [hPdeg,triangleInner_0]
    change 2*w (p 0)=w (p 0)+(X+Y)
    omega
  have h1 : unresolvedFee H u (.inr 1)=0 := by
    apply hFee0
    refine Or.inr (Or.inl (hT 1 ?_))
    rw [hPdeg,triangleInner_1]
    change 2*w (p 1)=w (p 1)+(X+Z)
    omega
  have h2 : unresolvedFee H u (.inr 2)<w (p 2) := by
    have hpos := (hP.1 2).1
    rcases hz with hz|⟨_,hY,hZ,hsmall⟩
    · have ht : TightAt H u (.inr 2) := by
        apply hT
        rw [hPdeg,triangleInner_2]
        change 2*w (p 2)=w (p 2)+(Y+Z)
        omega
      rw [hFee0 _ (Or.inr (Or.inl ht))]
      exact hpos
    · rcases hsmall with ⟨hw,hY₁,hZ₁⟩|hsmall
      · have hU : UnitAt H u (.inr 2) := by
          rintro (e|j) he hi
          · have hE : e=p 2 := (tri_external_port G v p w hP e 2 he).mp hi
            subst e
            exact hw
          · change Sum.inr (α := V) (triL j)=Sum.inr 2 ∨ Sum.inr (α := V) (triR j)=Sum.inr 2 at hi
            simp only [Sum.inr.injEq] at hi
            rcases (internal_at_two j).mp hi with rfl|rfl
            · exact hY₁
            · exact hZ₁
        rw [hFee0 _ (Or.inr (Or.inr hU))]
        exact hpos
      · rw [min_lt_iff] at hsmall
        rcases hsmall with hyc|hzc
        · apply lt_of_le_of_lt _ hyc
          apply unresolvedFee_le_incidence H u (.inr 2) (.inr 1)
          exact ⟨hY,Or.inr rfl⟩
        · apply lt_of_le_of_lt _ hzc
          apply unresolvedFee_le_incidence H u (.inr 2) (.inr 2)
          exact ⟨hZ,Or.inr rfl⟩
  have hOldV : unresolvedFee H u (.inl v)=0 := by
    apply hFee0
    left
    rw [tri_active_degree_old G v p w W v,if_pos rfl]
    decide
  change (∑ x : V ⊕ Fin 3, unresolvedFee H u x) < _
  rw [Fintype.sum_sum_type,Fin.sum_univ_three,h0,h1,zero_add,zero_add]
  rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ _ (mem_univ v),hOldV,add_zero,hFee]
  have hh : (∑ x ∈ univ.erase v, unresolvedFee H u (.inl x)) =
      ∑ x ∈ univ.erase v, unresolvedFee G w x := by
    apply sum_congr rfl
    intro x hx
    exact tri_old_fee G v p w W x (mem_erase.mp hx).1
  rw [hh]
  exact Nat.add_lt_add_left h2 _

#print axioms triangle_unresolved_fees

def NormalizedCore {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) : Prop :=
  ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W) (_ : DecidableEq F),
    ∃ (H : Multi W F) (t : F → ℕ),
      LooplessActive H t ∧ CutBalanced H t ∧ SubcubicActive H t ∧ (∀ v, GoodAt H t v) ∧
      (ParityWeighted G w → ParityWeighted H t) ∧
      (FaithfulCover H t → FaithfulCover G w)

noncomputable def totalUnresolved {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) : ℕ :=
  ∑ x : V, unresolvedFee G w x

/-- Termination of the cubic triangle normalization, with the exact conjugate
cover and parity relations preserved through every triangle gadget. -/
theorem normalize_cubic (decompose : CircuitDecompositionInput) (cone : CircuitConeInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (hL : LooplessActive G w) (hB : CutBalanced G w)
    (hS : SubcubicActive G w) : NormalizedCore G w := by
  classical
  have aux (n : ℕ) : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E],
      ∀ (G : Multi V E) (w : E → ℕ), totalUnresolved G w=n →
       LooplessActive G w → CutBalanced G w → SubcubicActive G w → NormalizedCore G w := by
    induction n using Nat.strong_induction_on with
    | h n hIH =>
      intro V E fiV fiE deV deE G w hn hL hB hS
      by_cases hg : ∀ v, GoodAt G w v
      · exact ⟨V,E,fiV,fiE,deV,deE,G,w,hL,hB,hS,hg,id,id⟩
      · obtain ⟨v,hv⟩ := not_forall.mp hg
        have hv3 : activeDegree G w v=3 := by
          by_contra! h
          exact hv (Or.inl h)
        obtain ⟨p,hP,hmin⟩ := minimum_cubic_ports G w v hL hv3
        obtain ⟨X,Y,Z,hBal,hX,hY,hZ⟩ := actual_triangle_replacement cone G v p w hP hL hB
          ⟨hmin _ (hP.1 0).1 (hP.1 0).2,hmin _ (hP.1 1).1 (hP.1 1).2⟩
        let W : Fin 3 → ℕ := ![X,Y,Z]
        let T := triangleGraph G v p
        let t := triWeights w W
        have hTL := tri_loopless G v p w W hL
        have hpaz := triangle_preserves_parity_and_subcubic G v p w hP hL X Y Z hX hY
        have hsT := hpaz.1 hS
        have hsmall : totalUnresolved T t<n := by
          rw [←hn]
          apply triangle_unresolved_fees G v p w hP hL X Y Z hX hY hv hmin
          by_cases h : (w (p 0)+w (p 1)+w (p 2))%2=0
          · exact Or.inl (by simpa [h] using hZ)
          · exact Or.inr (by simpa [h] using hZ)
        have hpT (he : ParityWeighted G w) : ParityWeighted T t := by
          apply hpaz.2
          refine ⟨he,?_⟩
          have hh := he v
          rw [cubic_port_sum G v p w hL (fun i => (hP.1 i).2) hP.2] at hh
          simpa [hh] using hZ
        obtain ⟨J,F,fiJ,fiF,deJ,deF,H,r,hHL,hHB,hHS,hHG,hHE,hHC⟩ :=
          hIH (totalUnresolved T t) hsmall (V ⊕ Fin 3) (E ⊕ Fin 3) T t rfl hTL hBal hsT
        exact ⟨J,F,fiJ,fiF,deJ,deF,H,r,hHL,hHB,hHS,hHG,hHE ∘ hpT,
          (triangle_cover_projects decompose G v p w W) ∘ hHC⟩
  exact aux _ V E G w rfl hL hB hS

theorem weighted_normalization_loopless (decompose : CircuitDecompositionInput) (cone : CircuitConeInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (hL : LooplessActive G w) (hB : CutBalanced G w) :
    NormalizedCore G w := by
  obtain ⟨J,F,fiJ,fiF,deJ,deF,H,r,hHL,hHB,hHS,hHE,hHC⟩ := reduce_to_subcubic decompose G w hL hB
  obtain ⟨I,D,fiI,fiD,deI,deD,K,z,hKL,hKB,hKS,hKG,hKE,hKC⟩ :=
    normalize_cubic decompose cone H r hHL hHB hHS
  exact ⟨I,D,fiI,fiD,deI,deD,K,z,hKL,hKB,hKS,hKG,hKE ∘ hHE,hHC ∘ hKC⟩

#print axioms weighted_normalization_loopless

def stripLoopWeight {V E : Type} [DecidableEq V] (G : Multi V E) (w : E → ℕ) : E → ℕ :=
  fun e => if G.left e=G.right e then 0 else w e

lemma strip_loop_cut {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (S : Shore V) :
    cut G (stripLoopWeight G w) S = cut G w S := by
  unfold cut
  apply sum_congr rfl
  intro e _
  by_cases h : G.left e=G.right e
  · simp [crossing,h]
  · simp [stripLoopWeight,h]

lemma strip_loop_balanced {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (h : CutBalanced G w) :
    CutBalanced G (stripLoopWeight G w) := by
  intro S e he
  have hl : G.left e≠G.right e := by
    intro hd
    simp [crossing,hd] at he
  rw [strip_loop_cut,stripLoopWeight,if_neg hl]
  exact h S e he

lemma strip_loop_parity {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (h : ParityWeighted G w) :
    ParityWeighted G (stripLoopWeight G w) := by
  intro v
  rw [←cut_singleton_degree,strip_loop_cut,cut_singleton_degree]
  exact h v

lemma singleton_loop {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (e : E) (h : G.left e=G.right e) : Circuit G {e} := by
  have hD (x : V) : DegreeAt G {e} x = if G.left e=x then 2 else 0 := by
    unfold DegreeAt halfDegree
    simp_rw [mem_singleton]
    have aux (f : E → V) : (∑ y : E, if f y=x then (if y=e then 1 else 0) else 0) =
      if f e=x then 1 else 0 := by
      rw [← sum_erase_add _ _ (mem_univ e)]
      have hz : (∑ y ∈ univ.erase e, if f y=x then (if y=e then 1 else 0) else 0) = 0 := by
        apply sum_eq_zero
        intro y hy
        by_cases h : f y=x <;> simp [h,(mem_erase.mp hy).1]
      simp [hz]
    rw [aux G.left,aux G.right,← h]
    by_cases h : G.left e=x <;> simp [h]
  refine ⟨⟨e,mem_singleton_self _⟩,?_,?_⟩
  · intro x
    rw [hD]
    by_cases hx : G.left e=x <;> simp [hx]
  · intro x y hx hy
    rw [hD] at hx hy
    have ax : G.left e=x := by by_contra hn; simp [hn] at hx
    have ay : G.left e=y := by by_contra hn; simp [hn] at hy
    subst x; subst y
    exact Relation.ReflTransGen.refl

theorem restore_loops_cover {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (h : FaithfulCover G (stripLoopWeight G w)) :
    FaithfulCover G w := by
  classical
  obtain ⟨n,L,hL,hcounts⟩ := h
  let c : E → ℕ := fun e => if G.left e=G.right e then 2*w e else 0
  let I := Fin n ⊕ (Σ e : E, Fin (c e))
  let f : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let M : I → Finset E := Sum.elim L (fun ij => {ij.1})
  refine ⟨Fintype.card I,M ∘ f.symm,?_,?_⟩
  · intro i
    cases hi : f.symm i with
    | inl j => simpa [Function.comp_def,hi,M] using hL j
    | inr j =>
      have hL : G.left j.1=G.right j.1 := by
        by_contra hn
        have hz : c j.1=0 := if_neg hn
        exact Nat.not_lt_zero _ (j.2.isLt.trans_eq hz)
      simpa [Function.comp_def,hi,M] using singleton_loop G j.1 hL
  · intro e
    have hS : (∑ i : Fin (Fintype.card I), if e∈(M ∘ f.symm) i then 1 else 0) =
       ∑ j : I, if e∈M j then 1 else 0 := by
      exact f.symm.sum_comp (fun x : I => if e∈M x then 1 else 0)
    rw [hS,Fintype.sum_sum_type,Fintype.sum_sigma]
    change (∑ j : Fin n, if e∈L j then 1 else 0) +
      (∑ x : E, ∑ _j : Fin (c x), if e∈({x}:Finset E) then 1 else 0) = _
    rw [hcounts]
    have hc : (∑ x : E, ∑ _j : Fin (c x), if e∈({x}:Finset E) then (1:ℕ) else 0) = c e := by
      simp [Finset.sum_const,nsmul_eq_mul, mul_ite]
    rw [hc]
    by_cases hh : G.left e=G.right e <;> simp [c,stripLoopWeight,hh]

theorem weighted_normalization (decompose : CircuitDecompositionInput) (cone : CircuitConeInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (hB : CutBalanced G w) : NormalizedCore G w := by
  let w₀ := stripLoopWeight G w
  have hL : LooplessActive G w₀ := by
    intro e he hn
    simp [w₀,stripLoopWeight,hn] at he
  obtain ⟨W,F,fiW,fiF,deW,deF,H,r,hHL,hHB,hHS,hHG,hHE,hHC⟩ :=
    weighted_normalization_loopless decompose cone G w₀ hL (strip_loop_balanced G w hB)
  exact ⟨W,F,fiW,fiF,deW,deF,H,r,hHL,hHB,hHS,hHG,
    hHE ∘ strip_loop_parity G w,restore_loops_cover G w ∘ hHC⟩

#print axioms weighted_normalization

def FaithfulStatement : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), CutBalanced G w → FaithfulCover G w

def EvenHalfStatement : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), CutBalanced G w → ParityWeighted G w → FaithfulCover G w

def RestrictedFaithfulActive : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), CutBalanced G w → LooplessActive G w →
    SubcubicActive G w → (∀ v : V, GoodAt G w v) → FaithfulCover G w

def RestrictedEvenHalfActive : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), CutBalanced G w → LooplessActive G w →
    SubcubicActive G w → ParityWeighted G w →
    (∀ v, activeDegree G w v=3 → TightAt G w v) → FaithfulCover G w

theorem seymour_cubic_normal_form_active (d : CircuitDecompositionInput) (c : CircuitConeInput) :
    (FaithfulStatement ↔ RestrictedFaithfulActive) ∧
    (EvenHalfStatement ↔ RestrictedEvenHalfActive) := by
  constructor
  · constructor
    · intro h V E _ _ _ _ G w hB _ _ _
      exact h V E G w hB
    · intro h V E _ _ _ _ G w hB
      obtain ⟨W,F,fiW,fiF,deW,deF,H,r,hL,hb,hS,hg,_,hp⟩ := weighted_normalization d c G w hB
      exact hp (h W F H r hb hL hS hg)
  · constructor
    · intro h V E _ _ _ _ G w hB _ _ hP _
      exact h V E G w hB hP
    · intro h V E _ _ _ _ G w hB hE
      obtain ⟨W,F,fiW,fiF,deW,deF,H,r,hL,hb,hS,hg,hP,hp⟩ := weighted_normalization d c G w hB
      have hP' := hP hE
      exact hp (h W F H r hb hL hS hP' (fun v hv => parity_cubic_good_is_tight H r v hL hP' hv (hg v)))

#print axioms seymour_cubic_normal_form_active
end OSP.Seymour
