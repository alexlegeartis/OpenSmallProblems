import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.ModEq

open scoped Classical
namespace OSP.CHRobust

abbrev Graph (V : Type*) := V → V → Prop

inductive Walk {V : Type*} (G : Graph V) : ℕ → V → V → Prop
  | nil (v) : Walk G 0 v v
  | cons {u v w n} : G u v → Walk G n v w → Walk G (n+1) u w

namespace Walk

theorem append {V : Type*} {G : Graph V} {a b c : V} {m n : ℕ}
    (P : Walk G m a b) (Q : Walk G n b c) : Walk G (m+n) a c := by
  induction P with
  | nil => simpa using Q
  | cons h _ ih =>
    simpa [Nat.succ_add] using Walk.cons h (ih Q)

theorem map {V X : Type*} {G : Graph V} {H : Graph X} (f : V → X)
    (hf : ∀ {a b}, G a b → H (f a) (f b)) {a b : V} {n : ℕ} (P : Walk G n a b) :
    Walk H n (f a) (f b) := by
  induction P with
  | nil => exact Walk.nil _
  | cons h _ ih => exact Walk.cons (hf h) ih

theorem one {V : Type*} {G : Graph V} {a b : V} (h : G a b) : Walk G 1 a b :=
  Walk.cons h (Walk.nil b)

theorem zero_eq {V : Type*} {G : Graph V} {a b : V} (h : Walk G 0 a b) : a=b := by
  cases h
  rfl

theorem potential {V : Type*} {G : Graph V} (φ : V → ℕ)
    (h : ∀ {a b}, G a b → φ b ≤ φ a + 1) {a b : V} {n : ℕ} (P : Walk G n a b) :
    φ b ≤ φ a+n := by
  induction P with
  | nil => omega
  | cons h' _ ih => have := h h'; omega

/-- An edge of penalty at least L cannot appear on an L−1-step cycle.
    No cycle rotation is needed. -/
theorem potential_or_clean {V : Type*} {G B : Graph V} (φ : V → ℕ) (L : ℕ)
    (h : ∀ {a b}, G a b → (B a b ∧ φ b ≤ φ a+1) ∨ φ b + L ≤ φ a+1)
    {a b : V} {n : ℕ} (P : Walk G n a b) :
    (Walk B n a b ∧ φ b ≤ φ a+n) ∨ φ b + L ≤ φ a+n := by
  induction P with
  | nil => exact Or.inl ⟨Walk.nil _,by omega⟩
  | cons e _ ih =>
    rcases h e with ⟨e',he⟩ | he
    · rcases ih with ⟨P',hP'⟩ | hP'
      · exact Or.inl ⟨Walk.cons e' P',by omega⟩
      · exact Or.inr (by omega)
    · rcases ih with ⟨_,hP'⟩ | hP' <;> exact Or.inr (by omega)

end Walk

def HighGirth {V : Type*} (G : Graph V) (ℓ : ℕ) : Prop :=
  ∀ v n, 0 < n → n ≤ ℓ → ¬ Walk G n v v

def Oriented {V : Type*} (G : Graph V) : Prop :=
  (∀ v, ¬ G v v) ∧ ∀ v w, G v w → ¬ G w v

theorem oriented_of_high_girth {V : Type*} {G : Graph V} {ℓ : ℕ}
    (h : HighGirth G ℓ) (hℓ : 2 ≤ ℓ) : Oriented G :=
  ⟨fun v hv => h v 1 (by omega) (by omega) (Walk.one hv),
    fun v w hv hw => h v 2 (by omega) hℓ (Walk.cons hv (Walk.one hw))⟩

def Strong {V : Type*} (G : Graph V) : Prop :=
  ∀ v w, ∃ n, Walk G n v w

def PositiveStrong {V : Type*} (G : Graph V) : Prop :=
  ∀ v w, ∃ n, 0 < n ∧ Walk G n v w

theorem Strong.positive {V : Type*} {G : Graph V} (h : Strong G)
    (hOut : ∀ v, ∃ w, G v w) : PositiveStrong G := by
  intro v w
  obtain ⟨u,hu⟩ := hOut v
  obtain ⟨n,hn⟩ := h u w
  exact ⟨n+1,by omega,Walk.cons hu hn⟩

noncomputable def dist {V : Type*} {G : Graph V} (h : Strong G) (a b : V) : ℕ :=
  Nat.find (h a b)
theorem dist_walk {V : Type*} {G : Graph V} (h : Strong G) (a b : V) :
    Walk G (dist h a b) a b := Nat.find_spec (h a b)
theorem dist_le {V : Type*} {G : Graph V} (h : Strong G) {a b : V} {n : ℕ}
    (P : Walk G n a b) : dist h a b ≤ n := Nat.find_min' (h a b) P
theorem dist_self {V : Type*} {G : Graph V} (h : Strong G) (a : V) :
    dist h a a = 0 := Nat.eq_zero_of_le_zero (dist_le h (Walk.nil a))
theorem dist_left_step {V : Type*} {G : Graph V} (h : Strong G) {a b c : V}
    (e : G a b) : dist h a c ≤ dist h b c + 1 :=
  dist_le h (Walk.cons e (dist_walk h b c))
theorem dist_right_step {V : Type*} {G : Graph V} (h : Strong G) {a b c : V}
    (e : G b c) : dist h a c ≤ dist h a b + 1 :=
  dist_le h ((dist_walk h a b).append (Walk.one e))

def Blowup {V X : Type*} (G : Graph V) : Graph (V × X) :=
  fun a b => G a.1 b.1

theorem blowup_high_girth {V X : Type*} {G : Graph V} {ℓ : ℕ} (h : HighGirth G ℓ) :
    HighGirth (@Blowup V X G) ℓ := by
  intro u n hn hn' P
  exact h u.1 n hn hn' (P.map Prod.fst (fun hp => hp))

theorem lift_walk_visible {V X : Type*} {G : Graph V} {live : V × X → Prop}
    (hvis : ∀ v, ∃ i, live (v,i))
    {a b : V} {n : ℕ} (P : Walk G n a b) (hn : 0 < n)
    {i j : X} (hi : live (a,i)) (hj : live (b,j)) :
    Walk (fun a b => live a ∧ live b ∧ Blowup G a b) n (a,i) (b,j) := by
  induction P generalizing i with
  | nil => omega
  | cons e P ih =>
    rename_i u v w k
    by_cases h0 : k = 0
    · subst k
      cases P
      exact Walk.one ⟨hi,hj,e⟩
    · obtain ⟨l,hl⟩ := hvis v
      exact Walk.cons ⟨hi,hl,e⟩ (ih (by omega) hl hj)

theorem visible_blowup_strong {V X : Type*} {G : Graph V}
    (h : PositiveStrong G) {live : V × X → Prop}
    (hvis : ∀ v, ∃ i, live (v,i)) (a b : V × X) (ha : live a) (hb : live b) :
    ∃ n, Walk (fun a b => live a ∧ live b ∧ Blowup G a b) n a b := by
  obtain ⟨n,hn,P⟩ := h a.1 b.1
  exact ⟨n,lift_walk_visible hvis P hn ha hb⟩

end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust
variable {V W X Y : Type*}

def Trim (F : Graph V) (x z : V×X) : Graph (V×X) :=
  fun a b => Blowup F a b ∧ ¬(a=x ∧ b=z)

def Join (F : Graph V) (H : Graph W) (x z : V×X) (e : W×Y)
    (T : W×Y → V×X → Prop) : Graph ((V×X) ⊕ (W×Y))
  | .inl a, .inl b => Trim F x z a b
  | .inr a, .inr b => Blowup H a b
  | .inl a, .inr b => a=x ∧ b=e
  | .inr a, .inl b => T a b

def Clean (F : Graph V) (H : Graph W) (x z : V×X)
    (T : W×Y → V×X → Prop) : Graph ((V×X) ⊕ (W×Y))
  | .inl a, .inl b => Trim F x z a b
  | .inr a, .inr b => Blowup H a b
  | .inl _, .inr _ => False
  | .inr a, .inl b => T a b

theorem clean_left {F : Graph V} {H : Graph W} {x z : V×X}
    {T : W×Y → V×X → Prop} {n : ℕ} {u : (V×X) ⊕ (W×Y)} {a : V×X}
    (P : Walk (Clean F H x z T) n (.inl a) u) :
    ∃ b : V×X, u=.inl b ∧ Walk (Blowup F) n a b := by
  generalize hq : (Sum.inl a : (V×X) ⊕ (W×Y)) = q at P
  induction P generalizing a with
  | nil => exact ⟨a,hq.symm,Walk.nil _⟩
  | cons h P ih =>
    subst_vars
    rename_i v w k
    cases v with
    | inl b =>
      obtain ⟨c,rfl,hP⟩ := ih rfl
      exact ⟨c,rfl,Walk.cons h.1 hP⟩
    | inr b => exact h.elim

theorem clean_right {F : Graph V} {H : Graph W} {x z : V×X}
    {T : W×Y → V×X → Prop} {n : ℕ} {a b : W×Y}
    (P : Walk (Clean F H x z T) n (.inr a) (.inr b)) :
    Walk (Blowup H) n a b := by
  generalize hu : (Sum.inr a : (V×X) ⊕ (W×Y)) = u at P
  generalize hv : (Sum.inr b : (V×X) ⊕ (W×Y)) = v at P
  induction P generalizing a b with
  | nil =>
    have he : a=b := Sum.inr.inj (hu.trans hv.symm)
    subst b
    exact Walk.nil _
  | cons h P ih =>
    subst_vars
    rename_i v k
    cases v with
    | inl c =>
      obtain ⟨_,he,_⟩ := clean_left P
      cases he
    | inr c => exact Walk.cons h (ih rfl rfl)

noncomputable def joinPotential {F : Graph V} {H : Graph W}
    (hF : Strong F) (hH : Strong H) (ℓ : ℕ) (x : V×X) (e : W×Y) :
    (V×X) ⊕ (W×Y) → ℕ
  | .inl a => ℓ - dist hF a.1 x.1
  | .inr a => min ℓ (dist hH e.1 a.1)

def Eligible {F : Graph V} {H : Graph W}
    (hF : Strong F) (hH : Strong H) (ℓ : ℕ) (x : V×X) (e : W×Y)
    (a : W×Y) (b : V×X) : Prop :=
  ℓ ≤ dist hH e.1 a.1 + dist hF b.1 x.1 + 1

theorem eligible_old_neighbors {F : Graph V} {H : Graph W}
    (hF : Strong F) (hH : Strong H) {ℓ : ℕ} (hg : HighGirth F ℓ)
    (x : V×X) (e a : W×Y) {b : V×X} (hb : F x.1 b.1) :
    Eligible hF hH ℓ x e a b := by
  have hwalk := Walk.cons hb (dist_walk hF b.1 x.1)
  unfold Eligible
  by_contra! hbad
  exact hg x.1 _ (by omega) (by omega) hwalk

theorem eligible_of_predecessor {F : Graph V} {H : Graph W}
    (hF : Strong F) (hH : Strong H) {ℓ : ℕ} (hg : HighGirth H ℓ)
    (x b : V×X) (e a : W×Y) (ha : H a.1 e.1) :
    Eligible hF hH ℓ x e a b := by
  have hwalk := (dist_walk hH e.1 a.1).append (Walk.one ha)
  unfold Eligible
  by_contra! hbad
  exact hg e.1 _ (by omega) (by omega) hwalk

theorem join_high_girth {F : Graph V} {H : Graph W}
    (hF : Strong F) (hH : Strong H) {ℓ : ℕ} (hgF : HighGirth F ℓ) (hgH : HighGirth H ℓ)
    (x z : V×X) (e : W×Y) (T : W×Y → V×X → Prop)
    (hT : ∀ a b, T a b → Eligible hF hH ℓ x e a b) :
    HighGirth (Join F H x z e T) ℓ := by
  let φ := joinPotential hF hH ℓ x e
  have steps {a b} (h : Join F H x z e T a b) :
      (Clean F H x z T a b ∧ φ b ≤ φ a+1) ∨ φ b+(ℓ+1) ≤ φ a+1 := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        left
        refine ⟨h,?_⟩
        change ℓ-dist hF b.1 x.1 ≤ ℓ-dist hF a.1 x.1+1
        have he := dist_left_step hF (c := x.1) (show F a.1 b.1 from h.1)
        omega
      | inr b =>
        change a=x ∧ b=e at h
        rcases h with ⟨rfl,rfl⟩
        right
        simp [φ,joinPotential,dist_self]
    | inr a =>
      cases b with
      | inl b =>
        left
        refine ⟨h,?_⟩
        change ℓ-dist hF b.1 x.1 ≤ min ℓ (dist hH e.1 a.1)+1
        have he := hT a b h
        unfold Eligible at he
        omega
      | inr b =>
        left
        refine ⟨h,?_⟩
        change min ℓ (dist hH e.1 b.1) ≤ min ℓ (dist hH e.1 a.1)+1
        have he := dist_right_step hH (a := e.1) (show H a.1 b.1 from h)
        omega
  intro a n hn hℓ P
  rcases P.potential_or_clean φ (ℓ+1) @steps with ⟨Q,hQ⟩ | hQ
  · cases a with
    | inl a =>
      obtain ⟨b,he,hP⟩ := clean_left Q
      cases Sum.inl.inj he
      exact blowup_high_girth hgF a n hn hℓ hP
    | inr a => exact blowup_high_girth hgH a n hn hℓ (clean_right Q)
  · omega

#print axioms join_high_girth
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

noncomputable def out {V : Type*} [Fintype V] (G : Graph V) (v : V) : Finset V :=
  Finset.univ.filter (G v)
theorem mem_out {V : Type*} [Fintype V] {G : Graph V} {v w : V} :
    w ∈ out G v ↔ G v w := by simp [out]
noncomputable def degree {V : Type*} [Fintype V] (G : Graph V) (v : V) : ℕ :=
  (out G v).card
def Regular {V : Type*} [Fintype V] (G : Graph V) (d : ℕ) : Prop :=
  ∀ v, degree G v = d
def Dominated {V : Type*} (G : Graph V) (s : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A.card ≤ s → ∃ v, ∀ u ∈ A, G v u

noncomputable def common {V : Type*} [Fintype V] (G : Graph V) (A : Finset V) : Finset V :=
  @Finset.filter V (fun v => ∀ u ∈ A, G v u) (Classical.decPred _) Finset.univ

theorem regular_positive {V : Type*} [Fintype V] {G : Graph V} {d : ℕ}
    (hG : Regular G d) (hd : 0 < d) :
    ∀ v, ∃ w, G v w := by
  intro v
  have hh : 0 < (out G v).card := by change 0 < degree G v; rwa [hG]
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hh
  exact ⟨w,mem_out.mp hw⟩
theorem dominated_has_incoming {V : Type*} {G : Graph V} {s : ℕ}
    (h : Dominated G s) (hs : 0 < s) (v : V) : ∃ u, G u v := by
  obtain ⟨u,hu⟩ := h {v} (by simp) (by simpa using (show 1≤s by omega))
  exact ⟨u,hu v (by simp)⟩

theorem Strong.positiveFromIncoming {V : Type*} {G : Graph V} (h : Strong G)
    (hin : ∀ v, ∃ u, G u v) : PositiveStrong G := by
  intro v w
  obtain ⟨u,hu⟩ := hin w
  obtain ⟨n,hn⟩ := h v u
  exact ⟨n+1,by omega,hn.append (Walk.one hu)⟩

theorem degree_blowup {V X : Type*} [Fintype V] [Fintype X] (G : Graph V) (v : V×X) :
    degree (Blowup G) v = degree G v.1 * Fintype.card X := by
  have he : out (Blowup G) v = (out G v.1).product (Finset.univ : Finset X) := by
    ext z
    simp [mem_out,Blowup]
  simp [degree,he]

theorem surviving_fiber {V X : Type*} [Fintype X] (R : Finset (V×X))
    (hR : R.card < Fintype.card X) (v : V) : ∃ x, (v,x) ∉ R := by
  by_contra! h
  let A := ({v} : Finset V).product (Finset.univ : Finset X)
  have hA : A ⊆ R := by
    intro a ha
    have ha' := (Finset.mem_product.mp ha).1
    rw [Finset.mem_singleton] at ha'
    have he : a=(v,a.2) := Prod.ext ha' rfl
    rw [he]
    apply h
  have hc := Finset.card_le_card hA
  simp [A] at hc
  omega

theorem count_common_blowup {V X : Type*} [Fintype V] [Fintype X]
    {G : Graph V} {s : ℕ} (hd : Dominated G s) (A : Finset (V×X))
    (hne : A.Nonempty) (hcard : A.card ≤ s) :
    Fintype.card X ≤ (common (Blowup G) A).card := by
  obtain ⟨u,hu⟩ := hd (A.image Prod.fst) (hne.image _)
    ((Finset.card_image_le).trans hcard)
  let B := ({u} : Finset V).product (Finset.univ : Finset X)
  have hB : B ⊆ common (Blowup G) A := by
    intro b hb
    have hb' := (Finset.mem_product.mp hb).1
    rw [Finset.mem_singleton] at hb'
    unfold common
    exact (@Finset.mem_filter (V×X) (fun v => ∀ u ∈ A, Blowup G v u) (Classical.decPred _) Finset.univ b).mpr ⟨Finset.mem_univ _, by
        intro z hz
        change G b.1 z.1
        rw [hb']
        exact hu z.1 (Finset.mem_image_of_mem _ hz)⟩
  have hc := Finset.card_le_card hB
  simpa [B] using hc

structure Network where
  V : Type
  finite : Fintype V
  edges : Graph V
attribute [instance] Network.finite
def order (G : Network) : ℕ := Fintype.card G.V
noncomputable def densityOf (G : Network) (d : ℕ) : ℝ := d / (order G : ℝ)
def robust (G : Network) (β : ℝ) (s : ℕ) : Prop :=
  (∀ R : Finset G.V, (R.card:ℝ) < β*order G →
    ∀ a b : G.V, a ∉ R → b ∉ R →
      ∃ n, Walk (fun u v => u ∉ R ∧ v ∉ R ∧ G.edges u v) n a b) ∧
  ∀ A : Finset G.V, A.Nonempty → A.card ≤ s → β*order G ≤ ((common G.edges A).card:ℝ)

def networkBlowup (G : Network) (m : ℕ) : Network :=
  ⟨G.V×Fin m,inferInstance,Blowup G.edges⟩
theorem order_blowup (G : Network) (m : ℕ) :
    order (networkBlowup G m) = order G*m := by
  change Fintype.card (G.V×Fin m) = Fintype.card G.V*m
  rw [Fintype.card_prod,Fintype.card_fin]

theorem robust_blowup (G : Network) {s m : ℕ} (ho : 0 < order G)
    (hs : PositiveStrong G.edges) (hd : Dominated G.edges s) :
    robust (networkBlowup G m) (1/(order G : ℝ)) s := by
  have ho' : 0 < (order G : ℝ) := by exact_mod_cast ho
  have he : (1/(order G:ℝ)) * (order (networkBlowup G m):ℝ) = m := by
    rw [order_blowup,Nat.cast_mul]
    field_simp
  constructor
  · intro R hR a b ha hb
    rw [he] at hR
    have hR' : R.card < Fintype.card (Fin m) := by simpa using (show R.card < m by exact_mod_cast hR)
    exact visible_blowup_strong hs (surviving_fiber R hR') a b ha hb
  · intro A hne hA
    rw [he]
    have hh := count_common_blowup hd A hne hA
    simp only [Fintype.card_fin] at hh
    exact_mod_cast hh

theorem regular_blowup (G : Network) {d m : ℕ} (h : Regular G.edges d) :
    Regular (networkBlowup G m).edges (d*m) := by
  intro v
  change G.V×Fin m at v
  change degree (Blowup G.edges) v = _
  rw [degree_blowup,h,Fintype.card_fin]

#print axioms robust_blowup
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust
variable {V W X Y : Type*} [Fintype V] [Fintype W] [Fintype X] [Fintype Y]

theorem finite_join_regular {F : Graph V} {H : Graph W} {d : ℕ}
    (hreg : Regular (@Blowup V X F) d) (x z : V×X) (e : W×Y)
    (hxz : F x.1 z.1) (T : W×Y → Finset (V×X))
    (hT : ∀ a, (T a).card + degree (Blowup H) a = d) :
    Regular (Join F H x z e (fun a b => b∈T a)) d := by
  intro v
  cases v with
  | inl a =>
    by_cases ha : a=x
    · subst a
      have he : out (Join F H x z e (fun a b => b∈T a)) (.inl x) =
          ((out (Blowup F) x).erase z).disjSum {e} := by
        ext b
        cases b with
        | inl b => simp [mem_out,Join,Trim,Blowup,ne_comm,and_comm]
        | inr b => simp [mem_out,Join]
      have hcard := Finset.card_erase_add_one (s := out (Blowup F) x) (a := z)
        (mem_out.mpr hxz)
      unfold Regular degree at hreg
      unfold degree
      rw [he,Finset.card_disjSum,Finset.card_singleton,hcard,hreg]
    · have he : out (Join F H x z e (fun a b => b∈T a)) (.inl a) =
          (out (Blowup F) a).disjSum (∅ : Finset (W×Y)) := by
        ext b
        cases b with
        | inl b => simp [mem_out,Join,Trim,ha]
        | inr b => simp [mem_out,Join,ha]
      unfold Regular degree at hreg
      unfold degree
      simpa [he] using hreg a
  | inr a =>
    have he : out (Join F H x z e (fun a b => b∈T a)) (.inr a) =
        (T a).disjSum (out (Blowup H) a) := by
      ext b
      cases b with
      | inl b => simp [mem_out,Join]
      | inr b => simp [mem_out,Join]
    unfold degree at hT ⊢
    rw [he,Finset.card_disjSum,hT]

theorem finset_resize {V : Type*} (A E : Finset V) {d : ℕ}
    (hAE : A⊆E) (ha : A.card ≤ d) (he : d ≤ E.card) :
    ∃ T : Finset V, A⊆T ∧ T⊆E ∧ T.card=d := by
  have hh := Finset.card_sdiff_add_card_eq_card hAE
  obtain ⟨C,hC,hCd⟩ := Finset.exists_subset_card_eq
    (show d-A.card ≤ (E\A).card by omega)
  refine ⟨A∪C,Finset.subset_union_left, Finset.union_subset hAE (hC.trans Finset.sdiff_subset),?_⟩
  have hdis : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro a ha hc
    exact (Finset.mem_sdiff.mp (hC hc)).2 ha
  rw [Finset.card_union_of_disjoint hdis,hCd]
  omega

theorem exists_right_edge_of_pos_walk {V : Type*} {G : Graph V} {a b : V} {n : ℕ}
    (P : Walk G n a b) (hn : 0 < n) : ∃ t, G t b := by
  induction P with
  | nil => omega
  | cons e P ih =>
    rename_i a c b k
    by_cases h : k=0
    · subst k
      cases P
      exact ⟨a,e⟩
    · exact ih (by omega)

theorem trim_strong {F : Graph V} (hF : PositiveStrong F) (ho : ∀ v, ¬F v v)
    (hav : ∀ i : X, ∃ j, j≠i)
    (x z : V×X) :
    Strong (Trim F x z) := by
  have hvis : ∀ v : V, ∃ i : X, (v,i) ≠ x := by
    intro v
    obtain ⟨i,hi⟩ := hav x.2
    exact ⟨i,fun h => hi (congrArg Prod.snd h)⟩
  have good (a b : V×X) (ha : a≠x) (hb : b≠x) :
      ∃ n, Walk (Trim F x z) n a b := by
    obtain ⟨n,P⟩ := visible_blowup_strong hF (live := fun a : V×X => a≠x) hvis a b ha hb
    exact ⟨n,P.map id (fun h => ⟨h.2.2,fun hh => h.1 hh.1⟩)⟩
  have hOut : ∃ u : V×X, u≠x ∧ Trim F x z x u := by
    obtain ⟨k,hk,P⟩ := hF x.1 x.1
    cases P with
    | nil => omega
    | cons e' Q =>
      rename_i v n
      obtain ⟨j,hj⟩ := hav z.2
      refine ⟨(v,j),?_,e',?_⟩
      · intro h
        have he := congrArg Prod.fst h
        change v=x.1 at he
        subst v
        exact ho _ e'
      · exact fun h => hj (congrArg Prod.snd h.2)
  have hIn : ∃ u : V×X, u≠x ∧ Trim F x z u x := by
    obtain ⟨k,hk,P⟩ := hF x.1 x.1
    obtain ⟨v,hv⟩ := exists_right_edge_of_pos_walk P hk
    obtain ⟨i,hi⟩ := hvis v
    exact ⟨(v,i),hi,hv,fun h => hi h.1⟩
  intro a b
  by_cases ha : a=x <;> by_cases hb : b=x
  · subst a; subst b; exact ⟨0,Walk.nil _⟩
  · subst a
    obtain ⟨u,hu,he⟩ := hOut
    obtain ⟨n,P⟩ := good u b hu hb
    exact ⟨_,Walk.cons he P⟩
  · subst b
    obtain ⟨u,hu,he⟩ := hIn
    obtain ⟨n,P⟩ := good a u ha hu
    exact ⟨_,P.append (Walk.one he)⟩
  · exact good a b ha hb

theorem join_strong {F : Graph V} {H : Graph W} {x z : V×X} {e : W×Y}
    {T : W×Y → V×X → Prop} (hF : Strong (Trim F x z)) (hH : PositiveStrong H)
    (hT : ∀ a, ∃ b, T a b) :
    Strong (Join F H x z e T) := by
  have left (a b : V×X) : ∃ n, Walk (Join F H x z e T) n (.inl a) (.inl b) := by
    obtain ⟨n,P⟩ := hF a b
    exact ⟨n,P.map Sum.inl (fun h => h)⟩
  have right (a b : W×Y) : ∃ n, Walk (Join F H x z e T) n (.inr a) (.inr b) := by
    obtain ⟨n,hn,P⟩ := hH a.1 b.1
    have h := lift_walk_visible (G := H) (live := fun _ : W×Y => True)
      (fun _ => ⟨e.2,trivial⟩) P hn (i := a.2) (j := b.2) trivial trivial
    exact ⟨n,h.map Sum.inr (fun he => he.2.2)⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => exact left a b
    | inr b =>
      obtain ⟨n,P⟩ := left a x
      obtain ⟨m,Q⟩ := right e b
      exact ⟨_,P.append (Walk.cons (show Join F H x z e T (.inl x) (.inr e) from ⟨rfl,rfl⟩) Q)⟩
  | inr a =>
    cases b with
    | inr b => exact right a b
    | inl b =>
      obtain ⟨u,hu⟩ := hT a
      obtain ⟨n,P⟩ := left u b
      exact ⟨_,Walk.cons (show Join F H x z e T (.inr a) (.inl u) from hu) P⟩

#print axioms finite_join_regular
#print axioms join_strong
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

theorem Walk.reverse {V : Type*} {G : Graph V} {u v : V} {n : ℕ} (P : Walk G n u v) :
    Walk (fun u v => G v u) n v u := by
  induction P with
  | nil => exact Walk.nil _
  | cons h _ ih => exact ih.append (Walk.one h)

noncomputable def reachable {V : Type*} [Fintype V] (G : Graph V) (v : V) : Finset V :=
  Finset.univ.filter fun w => ∃ n, Walk G n v w
theorem mem_reachable {V : Type*} [Fintype V] {G : Graph V} {v w : V} :
    w ∈ reachable G v ↔ ∃ n, Walk G n v w := by
  unfold reachable
  simp

theorem walk_closed_lift {V : Type*} {G : Graph V} {s : Finset V}
    (h : ∀ u∈s, ∀ v, G u v → v∈s) {n : ℕ} {u v : V}
    (P : Walk G n u v) (hu : u∈s) :
    ∃ hv : v∈s, Walk (fun a b : (↑s : Set V) => G a b) n ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction P with
  | nil => exact ⟨hu,Walk.nil _⟩
  | cons e _ ih =>
    obtain ⟨hv,Q⟩ := ih (h _ hu _ e)
    exact ⟨hv,Walk.cons e Q⟩

theorem sink_carrier {V : Type*} [Fintype V] [Nonempty V] (G : Graph V) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ u∈S, ∀ v, G u v → v∈S) ∧
      Strong (fun a b : (↑S : Set V) => G a b) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun v => (reachable G v).card) Finset.univ_nonempty
  let S := reachable G x
  have hS : S.Nonempty := ⟨x,mem_reachable.mpr ⟨0,Walk.nil _⟩⟩
  have hclose : ∀ u∈S, ∀ v, G u v → v∈S := by
    intro u hu v e
    obtain ⟨n,P⟩ := mem_reachable.mp hu
    exact mem_reachable.mpr ⟨n+1,P.append (Walk.one e)⟩
  refine ⟨S,hS,hclose,?_⟩
  intro a b
  have hsub : reachable G a.1 ⊆ S := by
    intro v hv
    obtain ⟨m,Q⟩ := mem_reachable.mp hv
    obtain ⟨n,P⟩ := mem_reachable.mp a.2
    exact mem_reachable.mpr ⟨n+m,P.append Q⟩
  have he : reachable G a.1 = S := Finset.eq_of_subset_of_card_le hsub (hx a.1 (Finset.mem_univ _))
  obtain ⟨n,P⟩ := mem_reachable.mp (show b.1 ∈ reachable G a.1 by rw [he]; exact b.2)
  obtain ⟨hb,Q⟩ := walk_closed_lift hclose P a.2
  exact ⟨n,Q⟩

theorem thin_outregular {V : Type*} [Fintype V] (G : Graph V) {d : ℕ}
    (h : ∀ v, d ≤ degree G v) :
    ∃ F : Graph V, Regular F d ∧ ∀ u v, F u v → G u v := by
  have he (v : V) : ∃ S ⊆ out G v, S.card=d :=
    Finset.exists_subset_card_eq (h v)
  let F : Graph V := fun u v => v ∈ Classical.choose (he u)
  refine ⟨F,?_,fun u v hv => mem_out.mp ((Classical.choose_spec (he u)).1 hv)⟩
  intro u
  have hOut : out F u = Classical.choose (he u) := by ext v; rw [mem_out]
  unfold degree
  rw [hOut,(Classical.choose_spec (he u)).2]

theorem induced_high_girth {V : Type*} {G : Graph V} {ℓ : ℕ} (hG : HighGirth G ℓ)
    (S : Finset V) : HighGirth (fun a b : (↑S : Set V) => G a b) ℓ := by
  intro v n hn hn' P
  exact hG v.1 n hn hn' (P.map Subtype.val (fun he => he))

theorem induced_regular_of_closed {V : Type*} [Fintype V] {G : Graph V} {d : ℕ}
    (hr : Regular G d) (S : Finset V) (hcl : ∀ u∈S,∀ v, G u v → v∈S) :
    Regular (fun a b : (↑S : Set V) => G a b) d := by
  intro u
  have he : (out (fun a b : (↑S : Set V) => G a b) u).map
      ⟨Subtype.val,Subtype.val_injective⟩ = out G u.1 := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
      apply mem_out.mpr
      exact (mem_out (G := fun a b : (↑S : Set V) => G a b)).mp hw
    · intro hv
      exact Finset.mem_map.mpr
        ⟨⟨v,hcl u.1 u.2 v (mem_out.mp hv)⟩,mem_out.mpr (mem_out.mp hv),rfl⟩
  have hh := congrArg Finset.card he
  simpa only [degree,Finset.card_map,hr u.1] using hh.trans (hr u.1)

theorem strict_seed {ℓ d : ℕ} (G : Network) (hG : HighGirth G.edges ℓ)
    (hn : 0 < order G) (hd : ∀ v, d ≤ degree G.edges v) :
    ∃ F : Network, 0 < order F ∧ order F ≤ order G ∧
      HighGirth F.edges ℓ ∧ Strong F.edges ∧ Regular F.edges d := by
  letI : Nonempty G.V := Fintype.card_pos_iff.mp hn
  obtain ⟨E,hreg,he⟩ := thin_outregular G.edges hd
  have hE : HighGirth E ℓ := fun v n hn' hℓ P => hG v n hn' hℓ (P.map id (he _ _))
  obtain ⟨S,hS,hcl,hstrong⟩ := sink_carrier E
  let F : Network := ⟨(↑S : Set G.V),inferInstance,fun a b => E a b⟩
  have hcard : order F = S.card := Fintype.card_coe S
  exact ⟨F,by rw [hcard]; exact Finset.card_pos.mpr hS,
    by rw [hcard]; exact Finset.card_le_univ S,
    induced_high_girth hE S,hstrong,induced_regular_of_closed hreg S hcl⟩

theorem source_dominated {ℓ s : ℕ} (G : Network) (hn : 0 < order G)
    (hg : HighGirth G.edges ℓ) (hD : Dominated G.edges s) :
    ∃ H : Network, 0 < order H ∧ HighGirth H.edges ℓ ∧ Strong H.edges ∧ Dominated H.edges s := by
  letI : Nonempty G.V := Fintype.card_pos_iff.mp hn
  obtain ⟨S,hS,hcl,hstr⟩ := sink_carrier (fun x y => G.edges y x)
  let H : Network := ⟨(↑S : Set G.V),inferInstance,fun a b => G.edges a b⟩
  have hcard : order H = S.card := Fintype.card_coe S
  refine ⟨H,by rw [hcard]; exact Finset.card_pos.mpr hS,induced_high_girth hg S,?_,?_⟩
  · intro x y
    obtain ⟨n,P⟩ := hstr y x
    exact ⟨n,P.reverse⟩
  · intro A hne hA
    let Z := A.map ⟨Subtype.val,Subtype.val_injective⟩
    have hz0 : Z.Nonempty := hne.map
    have hzc : Z.card ≤ s := by simpa [Z] using hA
    obtain ⟨u,hu⟩ := hD Z hz0 hzc
    obtain ⟨w,hw⟩ := hne
    have hin : u∈S := hcl w.1 w.2 u (hu w.1 (Finset.mem_map.mpr ⟨w,hw,rfl⟩))
    exact ⟨⟨u,hin⟩,fun a ha => hu a.1 (Finset.mem_map.mpr ⟨a,ha,rfl⟩)⟩

#print axioms strict_seed
#print axioms source_dominated
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

abbrev Label (b s : ℕ) := {A : Finset (Fin b) // A.card ≤ s}
abbrev Old (V : Type) (b t : ℕ) := V × (Fin b × Fin t)
abbrev Aux (W : Type) (b s : ℕ) := W × Label b s

noncomputable def labelled {V : Type} [Fintype V] {b t s : ℕ}
    (l : Label b s) : Finset (Old V b t) :=
  Finset.univ.product (l.1.product Finset.univ)

theorem mem_labelled {V : Type} [Fintype V] {b t s : ℕ} {l : Label b s} {u : Old V b t} :
    u ∈ labelled l ↔ u.2.1 ∈ l.1 := by
  simp [labelled]
theorem card_labelled {V : Type} [Fintype V] {b t s : ℕ} (l : Label b s) :
    (labelled (V := V) (t := t) l).card ≤ Fintype.card V*s*t := by
  have hc : (labelled (V:=V) (t:=t) l).card = Fintype.card V*(l.1.card*t) := by
    unfold labelled
    change ((Finset.univ : Finset V) ×ˢ (l.1 ×ˢ (Finset.univ : Finset (Fin t)))).card = _
    rw [Finset.card_product,Finset.card_product,Finset.card_univ,Finset.card_univ,Fintype.card_fin]
  rw [hc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l.2)

theorem join_dominated {V W : Type} [Fintype V] [Fintype W]
    {F : Graph V} {H : Graph W} {b t s ℓ : ℕ} (hg : HighGirth H ℓ)
    (hF : Strong F) (hH : Strong H) (hd : Dominated H s)
    (x z : Old V b t) (e : Aux W b s) (T : Aux W b s → Finset (Old V b t))
    (hT : ∀ a u, Eligible hF hH ℓ x e a u → u ∈ labelled a.2 → u ∈ T a) :
    Dominated (Join F H x z e (fun a v => v∈T a)) s := by
  intro A hA hAs
  let B := A.toRight.image Prod.fst
  have hB : B.card ≤ A.toRight.card := Finset.card_image_le
  by_cases hleft : A.toLeft.Nonempty
  · have hleftp := Finset.card_pos.mpr hleft
    have hsum := Finset.card_toLeft_add_card_toRight (u := A)
    have hc : (insert e.1 B).card ≤ s := by
      have hb := Finset.card_insert_le (s := B) (a := e.1)
      omega
    obtain ⟨v,hv⟩ := hd (insert e.1 B) (by simp) hc
    let l : Label b s := ⟨A.toLeft.image (fun u => u.2.1),
      Finset.card_image_le.trans (Finset.card_toLeft_le.trans hAs)⟩
    refine ⟨.inr (v,l),?_⟩
    intro y hy
    cases y with
    | inl u =>
      change u∈T (v,l)
      apply hT
      · apply eligible_of_predecessor hF hH hg
        exact hv e.1 (by simp)
      · apply mem_labelled.mpr
        exact Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr hy)
    | inr u =>
      exact hv u.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_toRight.mpr hy)))
  · have hne : A.toRight.Nonempty := by
      obtain ⟨u,hu⟩ := hA
      cases u with
      | inl u => exact False.elim (hleft ⟨u,Finset.mem_toLeft.mpr hu⟩)
      | inr u => exact ⟨u,Finset.mem_toRight.mpr hu⟩
    obtain ⟨v,hv⟩ := hd B (hne.image _) (hB.trans (Finset.card_toRight_le.trans hAs))
    refine ⟨.inr (v,e.2),?_⟩
    intro y hy
    cases y with
    | inl u => exact False.elim (hleft ⟨u,Finset.mem_toLeft.mpr hy⟩)
    | inr u => exact hv u.1 (Finset.mem_image_of_mem _ (Finset.mem_toRight.mpr hy))

theorem two_copies {b t : ℕ} (hb : 2 ≤ b) (i : Fin b×Fin t) :
    ∃ j : Fin b×Fin t, j≠i := by
  let f : Fin b := ⟨0,by omega⟩
  let g : Fin b := ⟨1,by omega⟩
  by_cases h : i.1=f
  · refine ⟨(g,i.2),?_⟩
    intro he
    have hh := (congrArg Prod.fst he).trans h
    exact (by decide : (1:ℕ)≠0) (congrArg Fin.val hh)
  · exact ⟨(f,i.2),fun he => h (congrArg Prod.fst he).symm⟩

theorem construct_one {ℓ s d b t : ℕ} (F H : Network)
    (hnF : 0 < order F) (hnH : 0 < order H)
    (hs : 0 < s) (hℓ : 2 ≤ ℓ) (hD : 0 < d) (hb : 2 ≤ b) (ht : 0 < t)
    (hgF : HighGirth F.edges ℓ) (hgH : HighGirth H.edges ℓ)
    (hf : Strong F.edges) (hh : Strong H.edges)
    (hreg : Regular F.edges d) (hdom : Dominated H.edges s)
    (hbudget : order F*s*t+order H*Fintype.card (Label b s) < d*(b*t)) :
    ∃ G : Network, order G = order F*(b*t)+order H*Fintype.card (Label b s) ∧
      HighGirth G.edges ℓ ∧ Strong G.edges ∧
      Regular G.edges (d*(b*t)) ∧ Dominated G.edges s := by
  letI : Nonempty F.V := Fintype.card_pos_iff.mp hnF
  letI : Nonempty H.V := Fintype.card_pos_iff.mp hnH
  let x : Old F.V b t := (Classical.choice inferInstance,⟨0,by omega⟩,⟨0,ht⟩)
  let e : Aux H.V b s := (Classical.choice inferInstance,⟨∅,by simp⟩)
  obtain ⟨z0,hz⟩ := regular_positive hreg hD x.1
  let z : Old F.V b t := (z0,x.2)
  let D := d*(b*t)
  have hRB : Regular (@Blowup F.V (Fin b×Fin t) F.edges) D := by
    intro v
    rw [degree_blowup,hreg]
    simp [D,Fintype.card_prod]
  let E (a : Aux H.V b s) : Finset (Old F.V b t) :=
    @Finset.filter _ (Eligible hf hh ℓ x e a) (Classical.decPred _) Finset.univ
  have hEm (a : Aux H.V b s) (v : Old F.V b t) :
      v∈E a ↔ Eligible hf hh ℓ x e a v := by simp [E]
  have hE (a : Aux H.V b s) : D ≤ (E a).card := by
    have hSub : out (Blowup F.edges) x ⊆ E a := by
      intro u hu
      exact (hEm a u).mpr (eligible_old_neighbors hf hh hgF x e a (show Blowup F.edges x u from mem_out.mp hu))
    exact (hRB x) ▸ Finset.card_le_card hSub
  let U (a : Aux H.V b s) : Finset (Old F.V b t) := labelled a.2 ∩ E a
  let c (a : Aux H.V b s) := degree (Blowup H.edges) a
  have hCc (a : Aux H.V b s) : c a ≤ order H*Fintype.card (Label b s) := by
    unfold c
    rw [degree_blowup]
    exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have hChoose (a : Aux H.V b s) :
      ∃ P : Finset (Old F.V b t), U a ⊆ P ∧ P ⊆ E a ∧ P.card = D-c a := by
    have hx : (U a).card ≤ order F*s*t :=
      (Finset.card_le_card Finset.inter_subset_left).trans (card_labelled a.2)
    exact finset_resize (U a) (E a) Finset.inter_subset_right
      (by have := hCc a; omega) ((Nat.sub_le _ _).trans (hE a))
  let T (a : Aux H.V b s) := Classical.choose (hChoose a)
  have hT (a : Aux H.V b s) := Classical.choose_spec (hChoose a)
  have hrc (a : Aux H.V b s) : (T a).card + c a = D := by
    rw [(hT a).2.2]
    have := hCc a
    omega
  let G : Network := ⟨(Old F.V b t) ⊕ (Aux H.V b s), inferInstance,
    Join F.edges H.edges x z e (fun a u => u∈T a)⟩
  have hcard : order G = order F*(b*t)+order H*Fintype.card (Label b s) := by
    change Fintype.card ((Old F.V b t) ⊕ (Aux H.V b s)) = _
    simp [Old,Aux,Fintype.card_sum,Fintype.card_prod,order]
  refine ⟨G,hcard,?_,?_,?_,?_⟩
  · apply join_high_girth hf hh hgF hgH
    intro a u hu
    exact (hEm a u).mp ((hT a).2.1 hu)
  · apply join_strong (trim_strong (hf.positive (regular_positive hreg hD))
      (oriented_of_high_girth hgF hℓ).1 (two_copies hb) x z)
      (hh.positiveFromIncoming (dominated_has_incoming hdom hs))
    intro a
    have hcpos : 0 < (T a).card := by
      rw [(hT a).2.2]
      have := hCc a
      omega
    exact Finset.card_pos.mp hcpos
  · exact finite_join_regular hRB x z e hz T hrc
  · apply join_dominated hgH hf hh hdom
    intro a u he hu
    exact (hT a).1 (Finset.mem_inter.mpr ⟨hu,(hEm a u).mpr he⟩)

#print axioms construct_one
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

/-- Anbalagan–Huang–Lovett–Norin–Vetta–Wu (2015), Theorem 11,
in the exact oriented, nonempty digraph formulation needed here. -/
def AuxDomination : Prop :=
  ∀ ℓ s : ℕ, 3 ≤ ℓ → 0 < s →
    ∃ H : Network, 0 < order H ∧ HighGirth H.edges ℓ ∧ Dominated H.edges s

def DenseSeed (ℓ : ℕ) (α : ℝ) : Prop :=
  ∃ G : Network, 0 < order G ∧ HighGirth G.edges ℓ ∧
    ∃ d : ℕ, (∀ v, d ≤ degree G.edges v) ∧ α < densityOf G d

def DensitySet (ℓ : ℕ) : Set ℝ :=
  {a | ∃ G : Network, 0 < order G ∧ HighGirth G.edges ℓ ∧
    ∃ d : ℕ, (∀ v, d ≤ degree G.edges v) ∧ a = densityOf G d}

noncomputable def threshold (ℓ : ℕ) : ℝ := sSup (DensitySet ℓ)

def RobustFamily (ℓ s : ℕ) (α : ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ N : ℕ, ∃ G : Network, N < order G ∧
    HighGirth G.edges ℓ ∧ Oriented G.edges ∧ robust G β s ∧
    ∃ d : ℕ, Regular G.edges d ∧ α < densityOf G d

theorem densitySet_nonempty (ℓ : ℕ) : (DensitySet ℓ).Nonempty := by
  let U : Network := ⟨Unit,inferInstance,fun _ _ => False⟩
  refine ⟨0,U,by decide,?_,0,fun _ => Nat.zero_le _,by simp [densityOf]⟩
  intro v n hn _ hP
  cases hP with
  | nil => omega
  | cons hf _ => exact hf

theorem densitySet_bounded (ℓ : ℕ) : BddAbove (DensitySet ℓ) := by
  refine ⟨1,?_⟩
  intro x hx
  obtain ⟨G,hn,_,d,hd,rfl⟩ := hx
  letI : Nonempty G.V := Fintype.card_pos_iff.mp hn
  let u : G.V := Classical.choice inferInstance
  have hh : d ≤ order G := (hd u).trans (Finset.card_le_univ _)
  unfold densityOf
  apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
  simpa only [one_mul] using (show (d:ℝ) ≤ order G by exact_mod_cast hh)

theorem has_seed_below_threshold {ℓ : ℕ} {α : ℝ} (h : α < threshold ℓ) :
    DenseSeed ℓ α := by
  obtain ⟨x,hx,ha⟩ := exists_lt_of_lt_csSup (densitySet_nonempty ℓ) h
  obtain ⟨G,hn,hG,d,hd,rfl⟩ := hx
  exact ⟨G,hn,hG,d,hd,ha⟩

theorem build_robust_family {ℓ s : ℕ} {α : ℝ} (hℓ : 3 ≤ ℓ) (hs : 0 < s)
    (ha : 0 ≤ α) (aux : AuxDomination) (seed : DenseSeed ℓ α) :
    RobustFamily ℓ s α := by
  obtain ⟨S,hnS,hgS,d,hd,hdens⟩ := seed
  obtain ⟨F,hnF,hle,hgF,hstrF,hdF⟩ := strict_seed S hgS hnS hd
  have hnS' : (0:ℝ) < order S := by exact_mod_cast hnS
  have hle' : (order F:ℝ) ≤ order S := by exact_mod_cast hle
  have hdens' : α*(order S:ℝ) < d := (lt_div_iff₀ hnS').mp hdens
  have hFd : α*(order F:ℝ) < d := (mul_le_mul_of_nonneg_left hle' ha).trans_lt hdens'
  have hdpos : 0 < d := by
    have hnon : (0:ℝ) ≤ α*(order F:ℝ) := by positivity
    exact_mod_cast hnon.trans_lt hFd
  obtain ⟨A,hnA,hgA,hdomA⟩ := aux ℓ s hℓ hs
  obtain ⟨H,hnH,hgH,hstrH,hdomH⟩ := source_dominated A hnA hgA hdomA
  let b := order F*s + 2
  let C := order H*Fintype.card (Label b s)
  let q := (d:ℝ)-α*(order F:ℝ)
  have hq : 0 < q := by dsimp [q]; linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (max (C:ℝ) (α*C/q))
  have hCt : C < t := by exact_mod_cast ((le_max_left _ _).trans_lt ht)
  have ht0 : 0 < t := by omega
  have hb0 : 2 ≤ b := by dsimp [b]; omega
  have hbd : order F*s+1 ≤ d*b := by
    have ht := Nat.mul_le_mul_right b (show 1≤d by omega)
    rw [Nat.one_mul] at ht
    dsimp [b] at *
    omega
  have hbudget : order F*s*t+C < d*(b*t) := by
    rw [← Nat.mul_assoc]
    have hh := Nat.mul_le_mul_right t hbd
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  obtain ⟨G,hGo,hGg,hGs,hGr,hGd⟩ := construct_one F H hnF hnH hs (by omega)
    hdpos hb0 ht0 hgF hgH hstrF hstrH hdF hdomH hbudget
  have hGpos : 0 < order G := by rw [hGo]; positivity
  have hGpos' : (0:ℝ) < order G := by exact_mod_cast hGpos
  have hnew : α < densityOf G (d*(b*t)) := by
    unfold densityOf
    apply (lt_div_iff₀ hGpos').mpr
    have hh := (div_lt_iff₀ hq).mp ((le_max_right _ _).trans_lt ht)
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1≤b by omega)
    have hbt : (t:ℝ) ≤ (b:ℝ)*(t:ℝ) := by nlinarith
    have hlt := hh.trans_le (mul_le_mul_of_nonneg_right hbt hq.le)
    rw [hGo]
    change α*((order F*(b*t)+C : ℕ):ℝ) < ((d*(b*t) : ℕ):ℝ)
    push_cast
    dsimp [q] at hlt
    nlinarith only [hlt]
  refine ⟨1/(order G:ℝ),by positivity,?_⟩
  intro N
  let m := N+1
  let B := networkBlowup G m
  have hm : 0 < m := by dsimp [m]; omega
  have hN : N < order B := by
    rw [order_blowup]
    have hh := Nat.mul_le_mul_right m (show 1≤order G by omega)
    simp only [Nat.one_mul] at hh
    exact (show N<m from Nat.lt_succ_self _).trans_le hh
  have hg : HighGirth B.edges ℓ := blowup_high_girth hGg
  have hDpos : 0 < d*(b*t) := by positivity
  have hrob := robust_blowup G (m:=m) hGpos (hGs.positive (regular_positive hGr hDpos)) hGd
  refine ⟨B,hN,hg,oriented_of_high_girth hg (by omega),hrob,(d*(b*t))*m,regular_blowup G hGr,?_⟩
  unfold densityOf at *
  rw [order_blowup]
  push_cast at hnew ⊢
  rw [mul_div_mul_right _ _ (show (m:ℝ)≠0 by exact_mod_cast hm.ne')]
  exact hnew

theorem robust_threshold {ℓ s : ℕ} {α : ℝ} (hℓ : 3 ≤ ℓ) (hs : 0 < s)
    (ha : 0 ≤ α) (aux : AuxDomination) :
    α < threshold ℓ ↔ RobustFamily ℓ s α := by
  refine ⟨fun h => build_robust_family hℓ hs ha aux (has_seed_below_threshold h),?_⟩
  rintro ⟨β,hβ,h⟩
  obtain ⟨G,hn,hg,_,_,d,hd,ha'⟩ := h 0
  have hm : densityOf G d ∈ DensitySet ℓ :=
    ⟨G,hn,hg,d,fun v => le_of_eq (hd v).symm,rfl⟩
  exact ha'.trans_le (le_csSup (densitySet_bounded ℓ) hm)

#print axioms robust_threshold
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

def Lex {V W : Type*} (F : Graph V) (H : Graph W) : Graph (V×W) :=
  fun a b => F a.1 b.1 ∨ (a.1=b.1 ∧ H a.2 b.2)

theorem walk_lex {V W : Type*} {F : Graph V} {H : Graph W}
    {a b : V×W} {n : ℕ} (P : Walk (Lex F H) n a b) :
    (∃ k, 0 < k ∧ k ≤ n ∧ Walk F k a.1 b.1) ∨ (a.1=b.1 ∧ Walk H n a.2 b.2) := by
  induction P with
  | nil => exact Or.inr ⟨rfl,Walk.nil _⟩
  | cons e Q ih =>
    rcases e with e|⟨he,e⟩
    · left
      rcases ih with ⟨k,hk,hkn,hQ⟩|⟨hh,_⟩
      · exact ⟨k+1,by omega,by omega,Walk.cons e hQ⟩
      · exact ⟨1,by omega,by omega,hh ▸ Walk.one e⟩
    · rcases ih with ⟨k,hk,hkn,hQ⟩|⟨hh,hQ⟩
      · exact Or.inl ⟨k,hk,by omega,he ▸ hQ⟩
      · exact Or.inr ⟨he.trans hh,Walk.cons e hQ⟩

theorem lex_high_girth {V W : Type*} {F : Graph V} {H : Graph W} {ℓ : ℕ}
    (hF : HighGirth F ℓ) (hH : HighGirth H ℓ) :
    HighGirth (Lex F H) ℓ := by
  intro u n hn hℓ P
  rcases walk_lex P with ⟨k,hk,hkn,Q⟩|⟨_,Q⟩
  · exact hF u.1 k hk (hkn.trans hℓ) Q
  · exact hH u.2 n hn hℓ Q

theorem lex_degree {V W : Type*} [Fintype V] [Fintype W] {F : Graph V} {H : Graph W}
    (ho : ∀ v, ¬F v v) (u : V×W) :
    degree (Lex F H) u = degree F u.1 * Fintype.card W + degree H u.2 := by
  let A := (out F u.1) ×ˢ (Finset.univ : Finset W)
  let B := ({u.1} : Finset V) ×ˢ (out H u.2)
  have he : out (Lex F H) u = A∪B := by
    ext v
    simp only [A,B,mem_out,Lex,Finset.mem_union,Finset.mem_product,Finset.mem_univ,and_true,
      Finset.mem_singleton,eq_comm]
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have ha := mem_out.mp (Finset.mem_product.mp hv).1
    have hb := Finset.mem_singleton.mp (Finset.mem_product.mp hw).1
    rw [hb] at ha
    exact ho _ ha
  unfold degree
  rw [he,Finset.card_union_of_disjoint hd]
  simp [A,B]

def FiniteViolation (ℓ : ℕ) : Prop :=
  ∃ G : Network, 0 < order G ∧ HighGirth G.edges ℓ ∧
    ∃ d : ℕ, (∀ v, d ≤ degree G.edges v) ∧ order G ≤ ℓ*d

def RestrictedViolation (ℓ s : ℕ) : Prop :=
  ∃ G : Network, 0 < order G ∧ HighGirth G.edges ℓ ∧
    (∃ β : ℝ, 0 < β ∧ robust G β s) ∧
    ∃ d : ℕ, Regular G.edges d ∧ order G ≤ ℓ*d

theorem improve_to_strict {ℓ : ℕ} (hℓ : 3≤ℓ) (h : FiniteViolation ℓ) :
    DenseSeed ℓ (1/(ℓ:ℝ)) := by
  obtain ⟨G,hn,hg,d,hd,hbound⟩ := h
  let H : Network := ⟨G.V×G.V,inferInstance,Lex G.edges G.edges⟩
  have ho : order H = order G * order G := by
    change Fintype.card (G.V×G.V) = _
    rw [Fintype.card_prod]
    rfl
  have hp : 0 < order H := by rw [ho]; positivity
  have hp' : (0:ℝ) < order H := by exact_mod_cast hp
  have hℓ' : (0:ℝ) < ℓ := by exact_mod_cast (show 0<ℓ by omega)
  have hdpos : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at hbound
    omega
  refine ⟨H,hp,lex_high_girth hg hg,d*order G+d,?_,?_⟩
  · intro v
    change G.V×G.V at v
    change d*order G+d ≤ degree (Lex G.edges G.edges) v
    rw [lex_degree (oriented_of_high_girth hg (by omega)).1]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hd v.1)) (hd v.2)
  · unfold densityOf
    apply (lt_div_iff₀ hp').mpr
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_lt_iff₀ hℓ').mpr
    rw [ho]
    have hh := Nat.mul_le_mul_right (order G) hbound
    have hsd : 0 < ℓ*d := by positivity
    have hf : order G * order G < (d*order G+d)*ℓ := by
      rw [Nat.add_mul, Nat.mul_right_comm d (order G) ℓ, Nat.mul_comm d ℓ]
      omega
    exact_mod_cast hf

theorem robust_counterexample_family_iff {ℓ s : ℕ} (hℓ : 3 ≤ ℓ) (hs : 0 < s)
    (aux : AuxDomination) :
    FiniteViolation ℓ ↔ RobustFamily ℓ s (1/(ℓ:ℝ)) := by
  refine ⟨fun h => build_robust_family hℓ hs (by positivity) aux
    (improve_to_strict hℓ h),?_⟩
  rintro ⟨b,hb,h⟩
  obtain ⟨G,hn,hg,_,_,d,hd,hdens⟩ := h 0
  refine ⟨G,hn,hg,d,fun v => le_of_eq (hd v).symm,?_⟩
  have hℓ' : (0:ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by omega)
  have hn' : (0:ℝ)<order G := by exact_mod_cast hn
  unfold densityOf at hdens
  have hh := (div_lt_div_iff₀ hℓ' hn').mp hdens
  rw [one_mul,mul_comm] at hh
  exact_mod_cast hh.le

theorem robust_restriction_iff {ℓ s : ℕ} (hℓ : 3 ≤ ℓ) (hs : 0 < s)
    (aux : AuxDomination) :
    FiniteViolation ℓ ↔ RestrictedViolation ℓ s := by
  refine ⟨?_ ,?_⟩
  · intro h
    obtain ⟨β,hβ,hFam⟩ := (robust_counterexample_family_iff hℓ hs aux).mp h
    obtain ⟨G,hn,hg,_,hrob,d,hd,hdens⟩ := hFam 0
    refine ⟨G,hn,hg,⟨β,hβ,hrob⟩,d,hd,?_⟩
    have hℓ' : (0:ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by omega)
    have hn' : (0:ℝ)<order G := by exact_mod_cast hn
    unfold densityOf at hdens
    have hh := (div_lt_div_iff₀ hℓ' hn').mp hdens
    rw [one_mul,mul_comm] at hh
    exact_mod_cast hh.le
  · rintro ⟨G,hn,hg,_,d,hd,hbound⟩
    exact ⟨G,hn,hg,d,fun v => le_of_eq (hd v).symm,hbound⟩

#print axioms robust_restriction_iff
#print axioms robust_counterexample_family_iff
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

def CyclicSteps (n d : ℕ) : Graph (Fin n) :=
  fun x y => ∃ j : Fin d, x.val + (j.val+1) ≡ y.val [MOD n]

theorem cyclic_walk_sum {n d k : ℕ} {x y : Fin n}
    (P : Walk (CyclicSteps n d) k x y) :
    ∃ a, k ≤ a ∧ a ≤ k*d ∧ x.val+a ≡ y.val [MOD n] := by
  induction P with
  | nil => exact ⟨0,by simp,by simp,by simpa using Nat.ModEq.refl (n:=n) _⟩
  | cons e P ih =>
    obtain ⟨s,hs,hS,hmod⟩ := ih
    obtain ⟨j,hj⟩ := e
    refine ⟨j.val+1+s,by have := j.isLt; omega,?_ ,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]
      have := j.isLt
      omega
    · rw [← Nat.add_assoc]
      exact (hj.add_right s).trans hmod

theorem cyclic_high_girth (ℓ d : ℕ) :
    HighGirth (CyclicSteps (ℓ*d+1) d) ℓ := by
  intro x k hk hℓ P
  obtain ⟨a,ha,hA,hm⟩ := cyclic_walk_sum P
  have hh : x.val+a ≡ x.val+0 [MOD ℓ*d+1] := by simpa using hm
  have hm' := Nat.ModEq.add_left_cancel' x.val hh
  have hlim : a < ℓ*d+1 := lt_of_le_of_lt (hA.trans (Nat.mul_le_mul_right _ hℓ)) (by omega)
  have hz : a = 0 := by
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hlim] using hm'
  omega

def shift (n d : ℕ) (hn : 0 < n) (x : Fin n) (j : Fin d) : Fin n :=
  ⟨(x.val+(j.val+1))%n,Nat.mod_lt _ hn⟩

theorem cyclic_regular {n d : ℕ} (hn : 0 < n) (hd : d<n) :
    Regular (CyclicSteps n d) d := by
  intro x
  have hf : Function.Injective (shift n d hn x) := by
    intro i j he
    have hm : x.val+(i.val+1) ≡ x.val+(j.val+1) [MOD n] :=
      congrArg Fin.val he
    have hm' := Nat.ModEq.add_left_cancel' x.val hm
    have hi : i.val+1<n := by have := i.isLt; omega
    have hj : j.val+1<n := by have := j.isLt; omega
    have hh : i.val+1=j.val+1 := by
      simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hm'
    exact Fin.ext (by omega)
  have he : out (CyclicSteps n d) x = Finset.univ.image (shift n d hn x) := by
    ext y
    rw [mem_out,Finset.mem_image]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,Finset.mem_univ _,Fin.ext ?_⟩
      change _%n=y.val
      unfold Nat.ModEq at hj
      rw [Nat.mod_eq_of_lt y.isLt] at hj
      exact hj
    · rintro ⟨j,_,rfl⟩
      exact ⟨j,by simp [shift,Nat.ModEq]⟩
  change (out (CyclicSteps n d) x).card=d
  rw [he,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]

theorem elementary_threshold_lower {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : 1/(ℓ:ℝ) ≤ threshold ℓ := by
  apply le_of_not_gt
  intro hbad
  have hf : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0<ℓ by omega)
  let g := threshold ℓ
  have hg : g*(ℓ:ℝ) < 1 := (lt_div_iff₀ hf).mp hbad
  have hpos : 0 < 1-g*(ℓ:ℝ) := by linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (max 1 (g/(1-g*(ℓ:ℝ))))
  let n := ℓ*d+1
  have hn : 0 < n := by dsimp [n]; omega
  have hd' : d<n := by
    have hh := Nat.mul_le_mul_right d (show 1 ≤ ℓ by omega)
    simp only [Nat.one_mul] at hh
    dsimp [n]
    omega
  let G : Network := ⟨Fin n,inferInstance,CyclicSteps n d⟩
  have horder : order G=n := Fintype.card_fin n
  have hG : densityOf G d ∈ DensitySet ℓ := by
    refine ⟨G,by rw [horder]; exact hn,cyclic_high_girth ℓ d,d,?_ ,rfl⟩
    intro u
    exact le_of_eq ((cyclic_regular hn hd') u).symm
  have hsup : densityOf G d ≤ g := le_csSup (densitySet_bounded ℓ) hG
  have hstrict : g < densityOf G d := by
    unfold densityOf
    rw [horder]
    apply (lt_div_iff₀ (by exact_mod_cast hn)).mpr
    have hh := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hd)
    dsimp [n]
    push_cast
    nlinarith only [hh]
  exact (not_le_of_gt hstrict) hsup

#print axioms elementary_threshold_lower
end OSP.CHRobust

open scoped Classical
namespace OSP.CHRobust

def SimpleCycle {V : Type*} (G : Graph V) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f n = f 0 ∧ (∀ j<n, G (f j) (f (j+1))) ∧
    Function.Injective (fun j : Fin n => f j.val)

theorem seq_walk {V : Type*} {G : Graph V} (f : ℕ → V) (n : ℕ)
    (hf : ∀ j<n, G (f j) (f (j+1))) : Walk G n (f 0) (f n) := by
  induction n generalizing f with
  | zero => exact Walk.nil _
  | succ n ih =>
    exact Walk.cons (hf 0 (by omega))
      (ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)))

theorem walk_seq {V : Type*} {G : Graph V} {n : ℕ} {a b : V} (P : Walk G n a b) :
    ∃ f : ℕ → V, f 0 = a ∧ f n = b ∧ (∀ j<n, G (f j) (f (j+1))) := by
  induction P with
  | nil => exact ⟨fun _ => _,rfl,rfl,by omega⟩
  | cons e Q ih =>
    rename_i x y z k
    obtain ⟨g,hg0,hgk,hg⟩ := ih
    let f : ℕ → V := fun j => match j with | 0 => x | i+1 => g i
    refine ⟨f,rfl,hgk,?_⟩
    intro j hj
    cases j with
    | zero => simpa [f,hg0] using e
    | succ j => exact hg j (by omega)

theorem highGirth_iff_no_simple_cycle {V : Type*} {G : Graph V} {ℓ : ℕ} :
    HighGirth G ℓ ↔ ∀ n, 0<n → n≤ℓ → ¬SimpleCycle G n := by
  constructor
  · intro h n hn hnℓ hc
    obtain ⟨f,hf,hseq,_⟩ := hc
    have hP := seq_walk f n hseq
    rw [hf] at hP
    exact h _ n hn hnℓ hP
  · intro h v n hn hnℓ P
    let q : ℕ → Prop := fun k => 0<k ∧ ∃ v, Walk G k v v
    have hq : ∃ k, q k := ⟨n,hn,v,P⟩
    let m := Nat.find hq
    obtain ⟨hm,w,Q⟩ := Nat.find_spec hq
    have hmn : m≤n := Nat.find_min' hq ⟨hn,v,P⟩
    obtain ⟨f,hf0,hfm,hseq⟩ := walk_seq Q
    apply h m hm (hmn.trans hnℓ)
    refine ⟨f,hfm.trans hf0.symm,hseq,?_⟩
    intro i j he
    apply Fin.ext
    by_contra hh
    have notRepeat (a b : Fin m) (hab : a.val<b.val) (heq : f a.val=f b.val) : False := by
      let g : ℕ → V := fun t => f (a.val+t)
      have hg : g (b.val-a.val)=g 0 := by
        dsimp [g]
        rw [show a.val+(b.val-a.val)=b.val by omega]
        exact heq.symm
      have hwalk := seq_walk g (b.val-a.val) (fun t ht => by
        change G (f (a.val+t)) (f (a.val+(t+1)))
        rw [← Nat.add_assoc]
        exact hseq _ (by have := b.isLt; omega))
      rw [hg] at hwalk
      have hz := Nat.find_min' hq (show q (b.val-a.val) from ⟨by omega,g 0,hwalk⟩)
      have := b.isLt
      omega
    rcases lt_or_gt_of_ne hh with hlt|hgt
    · exact notRepeat i j hlt he
    · exact notRepeat j i hgt he.symm

#print axioms highGirth_iff_no_simple_cycle
end OSP.CHRobust

namespace OSP.CHRobust

/-- Anbalagan–Huang–Lovett–Norin–Vetta–Wu, "Large supports are required for
    well-supported Nash equilibria", 2015, Theorem 11 (arXiv Theorem 4.4).
    Substitute k=ℓ+1 and take their domination parameter s. -/
def PublishedAuxiliary : Prop :=
  ∀ k s : ℕ, 1 ≤ k → 0 < s →
    ∃ H : Network, 0 < order H ∧
      (∀ n, 0 < n → n < k → ¬ SimpleCycle H.edges n) ∧ Dominated H.edges s

theorem auxiliary_of_published (h : PublishedAuxiliary) : AuxDomination := by
  intro ℓ s hℓ hs
  obtain ⟨H,hH,hg,hd⟩ := h (ℓ+1) s (by omega) hs
  exact ⟨H,hH,highGirth_iff_no_simple_cycle.mpr
    (fun n hn hnℓ => hg n hn (by omega)),hd⟩

def RobustDensitySet (ℓ s : ℕ) : Set ℝ :=
  {a | ∃ G : Network, 0 < order G ∧ HighGirth G.edges ℓ ∧
    (∃ β : ℝ, 0 < β ∧ robust G β s) ∧
    ∃ d : ℕ, Regular G.edges d ∧ a = densityOf G d}

theorem robust_sup_eq {ℓ s : ℕ} (hℓ : 3≤ℓ) (hs : 0<s) (aux : AuxDomination) :
    sSup (RobustDensitySet ℓ s) = threshold ℓ := by
  have hsub : RobustDensitySet ℓ s ⊆ DensitySet ℓ := by
    rintro x ⟨G,hn,hg,_,d,hd,hx⟩
    exact ⟨G,hn,hg,d,fun v => le_of_eq (hd v).symm,hx⟩
  have hb : BddAbove (RobustDensitySet ℓ s) := (densitySet_bounded ℓ).mono hsub
  have hpos : 0 < threshold ℓ := lt_of_lt_of_le (by positivity : 0 < 1/(ℓ:ℝ))
    (elementary_threshold_lower hℓ)
  obtain ⟨β,hβ,hfam⟩ := (robust_threshold hℓ hs (by norm_num : (0:ℝ)≤0) aux).mp hpos
  obtain ⟨G,hn,hg,_,hrob,d,hreg,hd⟩ := hfam 0
  have hmem : densityOf G d ∈ RobustDensitySet ℓ s :=
    ⟨G,hn,hg,⟨β,hβ,hrob⟩,d,hreg,rfl⟩
  refine le_antisymm (csSup_le ⟨_,hmem⟩ (fun _ hx =>
    le_csSup (densitySet_bounded ℓ) (hsub hx))) ?_
  apply le_of_not_gt
  intro hlt
  have hnonneg : 0 ≤ sSup (RobustDensitySet ℓ s) := hd.le.trans (le_csSup hb hmem)
  obtain ⟨β',hβ',hfam'⟩ := (robust_threshold hℓ hs hnonneg aux).mp hlt
  obtain ⟨G',hn',hg',_,hrob',d',hreg',hd'⟩ := hfam' 0
  exact (not_le_of_gt hd') (le_csSup hb ⟨G',hn',hg',⟨β',hβ',hrob'⟩,d',hreg',rfl⟩)

/-- Complete statement of the robust-threshold note, from its one external
    auxiliary theorem. The robust family has one β > 0 working at all orders. -/
theorem caccetta_haggkvist_robust (published : PublishedAuxiliary)
    {ℓ s : ℕ} (hℓ : 3 ≤ ℓ) (hs : 0 < s) :
    (1/(ℓ:ℝ) ≤ threshold ℓ) ∧ (sSup (RobustDensitySet ℓ s) = threshold ℓ) ∧
    (∀ α : ℝ, 0 ≤ α → (α < threshold ℓ ↔ RobustFamily ℓ s α)) ∧
    (FiniteViolation ℓ ↔ RestrictedViolation ℓ s) ∧
    (FiniteViolation ℓ ↔ RobustFamily ℓ s (1/(ℓ:ℝ))) :=
  ⟨elementary_threshold_lower hℓ, robust_sup_eq hℓ hs (auxiliary_of_published published),
    fun _ ha => robust_threshold hℓ hs ha (auxiliary_of_published published),
    robust_restriction_iff hℓ hs (auxiliary_of_published published),
    robust_counterexample_family_iff hℓ hs (auxiliary_of_published published)⟩

#print axioms caccetta_haggkvist_robust
end OSP.CHRobust
