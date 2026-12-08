import Mathlib.Tactic
namespace OSP.Hoang
open Finset
noncomputable section

variable {n : ℕ}
abbrev Vert (n : ℕ) := Fin n

def neighbors (A : Vert n → Vert n → Prop) [DecidableRel A] (v : Vert n) : Finset (Vert n) :=
  Finset.univ.filter (A v)
def degree (A : Vert n → Vert n → Prop) [DecidableRel A] (v : Vert n) : ℕ :=
  (neighbors A v).card
def universals (A : Vert n → Vert n → Prop) [DecidableRel A] : Finset (Vert n) :=
  Finset.univ.filter fun v => ∀ w, v ≠ w → A v w

def survives (A : Vert n → Vert n → Prop) (D : Finset (Vert n)) (v w : Vert n) : Prop :=
  v ∉ D ∧ w ∉ D ∧ A v w

def Tough (t : ℕ) (A : Vert n → Vert n → Prop) : Prop :=
  ∀ (D R : Finset (Vert n)),
    (∀ v ∈ R, v ∉ D) →
    (∀ v ∈ R, ∀ w ∈ R, v ≠ w →
      ¬ Relation.ReflTransGen (survives A D) v w) →
    2 ≤ R.card → t*R.card ≤ D.card

@[simp] theorem mem_neighbors {A : Vert n → Vert n → Prop} [DecidableRel A] {v w : Vert n} :
    w ∈ neighbors A v ↔ A v w := by simp [neighbors]
@[simp] theorem mem_universals {A : Vert n → Vert n → Prop} [DecidableRel A] {v : Vert n} :
    v ∈ universals A ↔ ∀ w, v ≠ w → A v w := by simp [universals]

theorem isolated_reach_eq {A : Vert n → Vert n → Prop} (D : Finset (Vert n))
    {v : Vert n} (hv : ∀ w, ¬survives A D v w)
    {w : Vert n} (h : Relation.ReflTransGen (survives A D) v w) : v=w := by
  induction h with
  | refl => rfl
  | tail h s ih =>
    rw [← ih] at s
    exact (hv _ s).elim

theorem min_degree_of_nonuniversal {A : Vert n → Vert n → Prop} [DecidableRel A]
    (hs : Symmetric A) (hi : Irreflexive A) {t : ℕ} (ht : Tough t A)
    {v w : Vert n} (hne : v≠w) (hno : ¬A v w) :
    2*t ≤ degree A v := by
  let D := neighbors A v
  let R : Finset (Vert n) := {v,w}
  have hv : v ∉ D := by simpa [D] using hi v
  have hw : w ∉ D := by simpa [D] using hno
  have hR : R.card=2 := by simp [R,hne]
  have hins : ∀ x∈R, x∉D := by
    intro x hx
    simp [R] at hx
    rcases hx with rfl|rfl <;> assumption
  have hIso : ∀ x, ¬survives A D v x := by
    intro x hh
    exact hh.2.1 (mem_neighbors.mpr hh.2.2)
  have hsym : Symmetric (survives A D) := by
    intro x y h
    exact ⟨h.2.1,h.1,hs h.2.2⟩
  letI : Std.Symm (survives A D) := ⟨hsym⟩
  have hsep : ∀ x∈R, ∀ y∈R, x≠y → ¬ Relation.ReflTransGen (survives A D) x y := by
    intro x hx y hy hxy hpath
    simp [R] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact hxy rfl
    · exact hxy (isolated_reach_eq D hIso hpath)
    · exact hxy (isolated_reach_eq D hIso (Std.Symm.symm _ _ hpath)).symm
    · exact hxy rfl
  have H := ht D R hins hsep (by omega)
  rw [hR] at H
  exact Nat.mul_comm t 2 ▸ H

theorem degree_universal_eq {A : Vert n → Vert n → Prop} [DecidableRel A]
    (hi : Irreflexive A) {v : Vert n} (hv : v ∈ universals A) :
    degree A v = n-1 := by
  have he : neighbors A v = Finset.univ.erase v := by
    ext x
    simp only [mem_neighbors,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro h eq
      subst x
      exact hi _ h
    · intro h
      exact mem_universals.mp hv _ h.symm
  rw [degree,he,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem degree_le {A : Vert n → Vert n → Prop} [DecidableRel A]
    (hi : Irreflexive A) (v : Vert n) : degree A v ≤ n-1 := by
  have H : neighbors A v ⊆ Finset.univ.erase v := by
    intro x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro ee
    subst x
    exact hi _ (mem_neighbors.mp hx)
  have hc := Finset.card_le_card H
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hc
  simpa [degree] using hc

theorem min_degree {A : Vert n → Vert n → Prop} [DecidableRel A]
    (hs : Symmetric A) (hi : Irreflexive A) {t : ℕ} (ht : Tough t A)
    (hnc : ∃ v w : Vert n, v≠w ∧ ¬A v w) (x : Vert n) : 2*t ≤ degree A x := by
  by_cases hx : x ∈ universals A
  · obtain ⟨v,w,hne,hno⟩ := hnc
    rw [degree_universal_eq hi hx]
    exact (min_degree_of_nonuniversal hs hi ht hne hno).trans (degree_le hi v)
  · have hh : ∃ w, x≠w ∧ ¬A x w := by simpa [mem_universals] using hx
    obtain ⟨w,hne,hno⟩ := hh
    exact min_degree_of_nonuniversal hs hi ht hne hno


theorem omega_bound {A : Vert n → Vert n → Prop} [DecidableRel A]
    (hs : Symmetric A) (hi : Irreflexive A) {t : ℕ} (ht2 : 2≤t) (ht : Tough t A)
    (L : Finset (Vert n)) {k : ℕ} (hk : L.card=k) (hk4 : 4≤k) (hkn : k+1<n)
    (hdeg : ∀ v∈L, degree A v≤k) : (universals A).card+2≤k := by
  classical
  by_contra! hbad
  let Ω := universals A
  have hnU (v : Vert n) (hv : v∈L) : v∉Ω := by
    intro h
    have d := degree_universal_eq hi h
    have hh := hdeg v hv
    omega
  have hsub (v : Vert n) (hv : v∈L) : Ω ⊆ neighbors A v := by
    intro w hw
    have hne : w≠v := by intro H; exact hnU v hv (H ▸ hw)
    exact mem_neighbors.mpr (hs (mem_universals.mp hw _ hne))
  let Rem (v : Vert n) := neighbors A v \ Ω
  have hsum (v : Vert n) (hv : v∈L) : (Rem v).card+Ω.card≤k :=
    (card_sdiff_add_card_eq_card (hsub v hv)).le.trans (hdeg v hv)
  have hΩ : Ω.card≤k := by
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<L.card)
    exact (Nat.le_add_left _ _).trans (hsum v hv)
  change k<Ω.card+2 at hbad
  have hrem (v : Vert n) (hv : v∈L) : (Rem v).card≤1 := by
    have h := hsum v hv
    omega
  have huniq {v w z : Vert n} (hv : v∈L) (vw : A v w) (vz : A v z)
      (hw : w∉Ω) (hz : z∉Ω) : w=z :=
    card_le_one.mp (hrem v hv) _ (mem_sdiff.mpr ⟨mem_neighbors.mpr vw,hw⟩)
      _ (mem_sdiff.mpr ⟨mem_neighbors.mpr vz,hz⟩)
  by_cases he : Ω.card=k
  · have hh (v : Vert n) (hv : v∈L) : ∀ w, ¬survives A Ω v w := by
      intro w hw
      have hw' : w∈Rem v := mem_sdiff.mpr ⟨mem_neighbors.mpr hw.2.2,hw.2.1⟩
      have hh := hsum v hv
      have hp := card_pos.mpr (show (Rem v).Nonempty from ⟨w,hw'⟩)
      omega
    have ht' := ht Ω L hnU (fun v hv w _ hne hpath =>
      hne (isolated_reach_eq Ω (hh v hv) hpath)) (by omega)
    have htk : 2*k ≤ t*k := Nat.mul_le_mul_right _ ht2
    rw [hk,he] at ht'
    omega
  have hΩ' : Ω.card<k := lt_of_le_of_ne hΩ he
  let I := L.filter fun v => ∀ w∈L, ¬A v w
  let R := L.filter fun v => ∀ w∈L, A v w → v<w
  have hRL : R ⊆ L := filter_subset _ _
  have hIL : I ⊆ L := filter_subset _ _
  have hIR : I ⊆ R := by
    intro v hv
    obtain ⟨hvL,hiso⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvL,fun w hw h => (hiso w hw h).elim⟩
  have hp (v : Vert n) (hv : v∈L\R) : ∃ w, w∈R\I ∧ A v w := by
    obtain ⟨hvL,hvR⟩ := mem_sdiff.mp hv
    have hh : ¬∀ w∈L, A v w → v<w := fun h => hvR (mem_filter.mpr ⟨hvL,h⟩)
    push_neg at hh
    obtain ⟨w,hwL,hvw,hwv⟩ := hh
    have hwlt : w<v := lt_of_le_of_ne hwv (fun eq => hi _ (eq ▸ hvw))
    have hwR : w∈R := mem_filter.mpr ⟨hwL,fun z hz hwz => by
      have ee : v=z := huniq hwL (hs hvw) hwz (hnU v hvL) (hnU z hz)
      simpa [←ee] using hwlt⟩
    have hwI : w∉I := fun H => (mem_filter.mp H).2 v hvL (hs hvw)
    exact ⟨w,mem_sdiff.mpr ⟨hwR,hwI⟩,hvw⟩
  let partner (v : Vert n) : Vert n := if hv : v∈L\R then (hp v hv).choose else v
  have hspec (v : Vert n) (hv : v∈L\R) : partner v∈R\I ∧ A v (partner v) := by
    unfold partner
    rw [dif_pos hv]
    exact (hp v hv).choose_spec
  have hcount : (L\R).card≤(R\I).card := card_le_card_of_injOn partner
    (fun v hv => (hspec v hv).1) (by
      intro v hv w hw heq
      have hvL := (mem_sdiff.mp hv).1
      have hwL := (mem_sdiff.mp hw).1
      have hpr : partner v∈L := hRL (mem_sdiff.mp (hspec v hv).1).1
      have h1 := hs (hspec v hv).2
      have h2 := hs (hspec w hw).2
      rw [←heq] at h2
      exact huniq hpr h1 h2 (hnU v hvL) (hnU w hwL))
  have hcnt1 := card_sdiff_add_card_eq_card hRL
  have hcnt2 := card_sdiff_add_card_eq_card hIR
  have hRlarge : k+I.card≤2*R.card := by omega
  have hRtwo : 2≤R.card := by omega
  let X := I.biUnion fun v => Rem v \ L
  let D := Ω ∪ X
  have hXd : X.card≤I.card := by
    refine card_biUnion_le.trans ?_
    have H := Finset.sum_le_sum (s:=I)
      (fun v hv => (card_le_card (sdiff_subset : Rem v \ L ⊆ Rem v)).trans (hrem v (hIL hv)))
    simpa using H
  have hD : D.card≤Ω.card+I.card := (Finset.card_union_le Ω X).trans (Nat.add_le_add_left hXd _)
  have hLD (v : Vert n) (hv : v∈L) : v∉D := by
    intro hh
    obtain hu|hx := mem_union.mp hh
    · exact hnU v hv hu
    · obtain ⟨u,hu,huv⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp huv).2 hv
  have hStep {v w : Vert n} (hv : v∈L) (hr : survives A D v w) : w∈L := by
    by_contra hw
    have hwΩ : w∉Ω := fun h => hr.2.1 (mem_union_left _ h)
    have hvI : v∈I := by
      refine mem_filter.mpr ⟨hv,fun z hz hvz => ?_⟩
      exact hw (huniq hv hvz hr.2.2 (hnU z hz) hwΩ ▸ hz)
    exact hr.2.1 (mem_union_right _ (mem_biUnion.mpr
      ⟨v,hvI,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_neighbors.mpr hr.2.2,hwΩ⟩,hw⟩⟩))
  have hshort {v w : Vert n} (hv : v∈L)
      (hp : Relation.ReflTransGen (survives A D) v w) : v=w ∨ (w∈L ∧ A v w) := by
    induction hp with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl|⟨hb,hvb⟩
      · exact Or.inr ⟨hStep hv hbc,hbc.2.2⟩
      · have hc := hStep hb hbc
        exact Or.inl (huniq hb (hs hvb) hbc.2.2 (hnU _ hv) (hnU _ hc))
  have hsep {v w : Vert n} (hv : v∈R) (hw : w∈R) (hne : v≠w) :
      ¬Relation.ReflTransGen (survives A D) v w := by
    intro hpath
    rcases hshort (hRL hv) hpath with h|⟨hwL,hvw⟩
    · exact hne h
    · have h1 := (mem_filter.mp hv).2 w hwL hvw
      have h2 := (mem_filter.mp hw).2 v (hRL hv) (hs hvw)
      exact lt_asymm h1 h2
  have hT := ht D R (fun v hv => hLD v (hRL hv)) (fun v hv w hw => hsep hv hw) hRtwo
  have htr : 2*R.card≤t*R.card := Nat.mul_le_mul_right _ ht2
  omega

#print axioms omega_bound

#print axioms min_degree
end
end OSP.Hoang
