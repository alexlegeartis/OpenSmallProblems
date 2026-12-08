import HoangClosureFacts
namespace OSP.Hoang
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def next (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def Hamiltonian (A : Fin n→Fin n→Prop) : Prop :=
  ∃ p : Fin n≃Fin n, ∀ i, A (p i) (p (next i))

def Extends (A B : Fin n→Fin n→Prop) : Prop := ∀ u v, A u v → B u v

def addEdge (A : Fin n→Fin n→Prop) (u v : Fin n) (x y : Fin n) : Prop :=
  A x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)

/-- Hoàng–Robin (2024), Lemmas 2.1 and 2.2 (ε=1 in Lemma 2.2). -/
def HoangRobinInput : Prop :=
  ∀ (n q : ℕ) (A : Fin n→Fin n→Prop) [DecidableRel A],
    3 ≤ n → (q=1 ∨ q=2) → Symmetric A → Irreflexive A → Tough (q+1) A →
    ∀ u v, u≠v → ¬ A u v → n ≤ degree A u+degree A v+q →
      Hamiltonian (addEdge A u v) → Hamiltonian A

/-- Hoàng (1995), Theorem 3, contrapositive of the P(t) degree theorem, t=2,3. -/
def HoangDegreeInput : Prop :=
  ∀ (n q : ℕ) (A : Fin n→Fin n→Prop) [DecidableRel A] (e : Fin n≃Fin n),
    3 ≤ n → (q=1 ∨ q=2) → Symmetric A → Irreflexive A → Tough (q+1) A →
    Sorted n (ranked (degree A) e) →
    (∀ i, q+1 ≤ i → i ≤ middle n → ranked (degree A) e i ≤ i →
      n-i ≤ ranked (degree A) e (n-i+(q+1))) → Hamiltonian A

/-- Bauer–Broersma–van den Heuvel–Veldman (1995), Corollary 12, minimum degree
strictly greater than n/(3+1)-1 suffices in a 3-tough graph. -/
def BauerDegreeInput : Prop :=
  ∀ (n : ℕ) (A : Fin n→Fin n→Prop) [DecidableRel A] (δ : ℕ),
    3 ≤ n → Symmetric A → Irreflexive A → Tough 3 A →
    (∀ v, δ ≤ degree A v) → n < 4*(δ+1) → Hamiltonian A

theorem noncomplete_of_nonham {A : Fin n→Fin n→Prop} (hn : 3 ≤ n) (h : ¬Hamiltonian A) :
    ∃ u v, u≠v ∧ ¬A u v := by
  by_contra! hc
  apply h
  refine ⟨Equiv.refl _,fun i => hc _ _ ?_⟩
  intro he
  have H := congrArg Fin.val he
  change i.val=(i.val+1)%n at H
  have hi := i.isLt
  by_cases hLt : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hLt] at H; omega
  · have hs : i.val+1=n := by omega
    rw [hs,Nat.mod_self] at H
    omega

theorem toughness_extends {t : ℕ} {A B : Fin n→Fin n→Prop} (h : Extends A B) (hA : Tough t A) :
    Tough t B := by
  intro D R hs hr h2
  apply hA D R hs _ h2
  intro v hv w hw hne hp
  apply hr v hv w hw hne
  have liftPath {x y : Fin n} (hpath : Relation.ReflTransGen (survives A D) x y) :
      Relation.ReflTransGen (survives B D) x y := by
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u z huz hstep ih =>
      exact ih.tail ⟨hstep.1,hstep.2.1,h u z hstep.2.2⟩
  exact liftPath hp

theorem degree_extends {A B : Fin n→Fin n→Prop} [DecidableRel A] [DecidableRel B]
    (h : Extends A B) : ∀ v, degree A v ≤ degree B v := by
  intro v
  exact card_le_card (fun w hw => mem_neighbors.mpr (h v w (mem_neighbors.mp hw)))

def graphEdges (A : Fin n→Fin n→Prop) [DecidableRel A] : Finset (Fin n×Fin n) :=
  univ.filter (fun p => A p.1 p.2)

@[simp] theorem mem_graphEdges (A : Fin n→Fin n→Prop) [DecidableRel A] (p : Fin n×Fin n) :
    p∈graphEdges A ↔ A p.1 p.2 := by simp [graphEdges]

theorem graphEdges_le (A : Fin n→Fin n→Prop) [DecidableRel A] : (graphEdges A).card ≤ n*n := by
  simpa using card_le_univ (graphEdges A)

theorem graphEdges_add_gt (A : Fin n→Fin n→Prop) [DecidableRel A]
    (u v : Fin n) (hno : ¬A u v) :
    (graphEdges A).card < (graphEdges (addEdge A u v)).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨fun p hp => (mem_graphEdges _ _).mpr (Or.inl ((mem_graphEdges _ _).mp hp)),?_⟩
  intro he
  apply hno
  have hm : (u,v)∈graphEdges (addEdge A u v) := (mem_graphEdges _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  exact (mem_graphEdges _ _).mp (he ▸ hm)

theorem addEdge_sym {A : Fin n→Fin n→Prop} (hs : Symmetric A) (u v : Fin n) :
    Symmetric (addEdge A u v) := by
  intro x y h
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (hs h)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem addEdge_irr {A : Fin n→Fin n→Prop} (hi : Irreflexive A) {u v : Fin n} (hne : u≠v) :
    Irreflexive (addEdge A u v) := by
  intro x h
  rcases h with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hi x h
  · exact hne (h₁.symm.trans h₂)
  · exact hne (h₂.symm.trans h₁)

theorem maximal_closed (hHR : HoangRobinInput) (hn : 3 ≤ n) {q : ℕ} (hq : q=1 ∨ q=2)
    (A : Fin n→Fin n→Prop) (hs : Symmetric A) (hi : Irreflexive A)
    (ht : Tough (q+1) A) (hNo : ¬Hamiltonian A) :
    ∃ B : Fin n→Fin n→Prop, Symmetric B ∧ Irreflexive B ∧ Tough (q+1) B ∧
      Extends A B ∧ (¬Hamiltonian B) ∧ DegreeClosed q B := by
  let P (k : ℕ) := ∃ B : Fin n→Fin n→Prop, Symmetric B ∧ Irreflexive B ∧ Tough (q+1) B ∧
    Extends A B ∧ (¬Hamiltonian B) ∧ n*n-(graphEdges B).card=k
  have hP : ∃ k, P k := ⟨_, A,hs,hi,ht,fun _ _ h => h,hNo,rfl⟩
  obtain ⟨B,hBsym,hBirr,hBt,hBE,hBno,hBk⟩ := Nat.find_spec hP
  refine ⟨B,hBsym,hBirr,hBt,hBE,hBno,?_⟩
  intro u v hne hd
  by_contra! hno
  let C := addEdge B u v
  have extBC : Extends B C := fun _ _ h => Or.inl h
  have hCs : Symmetric C := addEdge_sym hBsym _ _
  have hCi : Irreflexive C := addEdge_irr hBirr hne
  have hCt := toughness_extends extBC hBt
  have hCn : ¬Hamiltonian C := fun hc => hBno (hHR n q B hn hq hBsym hBirr hBt u v hne hno hd hc)
  have hBnd := Nat.find_min' hP (show P (n*n-(graphEdges C).card) by
    exact ⟨C,hCs,hCi,hCt,fun u v hh => extBC u v (hBE u v hh),hCn,rfl⟩)
  rw [← hBk] at hBnd
  have hlt := graphEdges_add_gt B u v hno
  have hCbound := graphEdges_le C
  change (graphEdges B).card < (graphEdges C).card at hlt
  omega

#print axioms maximal_closed
end
end OSP.Hoang
