import Init

namespace OSP.TypicalK2tMarkedEncoding

/-- Canonical orientation stores an unordered, nonloop original vertex pair. -/
structure Edge where
  u : Nat
  v : Nat
  ordered : u < v
  deriving DecidableEq

structure Port where
  row : Nat
  smallPart : Nat
  deriving DecidableEq

structure SplitEdge where
  left : Port
  right : Port
  orderedRows : left.row < right.row

def SplitEdge.physical (e : SplitEdge) : Edge := ⟨e.left.row,e.right.row,e.orderedRows⟩

inductive Route where
  | coarseCap | simplify | shortPair | largePart | keep

/-- These are the original four deletion records plus the matching on
(row, small part) ports. The container selectors determine a plan separately. -/
structure Buckets where
  coarseCap : List Edge := []
  simplify : List Edge := []
  shortPair : List Edge := []
  largePart : List Edge := []
  matching : List SplitEdge := []

structure Plan where
  coarseHost : Nat
  innerContainer : Nat
  route : Edge → Route
  leftPart : Edge → Nat
  rightPart : Edge → Nat

def split (p : Plan) (e : Edge) : SplitEdge :=
  ⟨⟨e.u,p.leftPart e⟩,⟨e.v,p.rightPart e⟩,e.ordered⟩

@[simp] theorem physical_split (p : Plan) (e : Edge) : (split p e).physical=e := by
  cases e
  rfl

theorem split_injective (p : Plan) {e f : Edge} (h : split p e=split p f) : e=f := by
  simpa using congrArg SplitEdge.physical h

def put (p : Plan) (e : Edge) (r : Buckets) : Buckets :=
  match p.route e with
  | .coarseCap => {r with coarseCap := e::r.coarseCap}
  | .simplify => {r with simplify := e::r.simplify}
  | .shortPair => {r with shortPair := e::r.shortPair}
  | .largePart => {r with largePart := e::r.largePart}
  | .keep => {r with matching := split p e::r.matching}

def encodeBuckets (p : Plan) : List Edge → Buckets
  | [] => {}
  | e::es => put p e (encodeBuckets p es)

def removed (r : Buckets) : List Edge := r.coarseCap++r.simplify++r.shortPair++r.largePart
def recovered (r : Buckets) : List Edge := removed r ++ r.matching.map SplitEdge.physical

structure Record where
  coarseHost : Nat
  innerContainer : Nat
  data : Buckets

def encode (p : Plan) (es : List Edge) : Record := ⟨p.coarseHost,p.innerContainer,encodeBuckets p es⟩

theorem membership_preserved (p : Plan) (es : List Edge) (x : Edge) :
    x ∈ recovered (encodeBuckets p es) ↔ x ∈ es := by
  induction es with
  | nil => simp [encodeBuckets,recovered,removed]
  | cons e es ih =>
    by_cases hx : x=e
    · subst x
      cases h : p.route e <;> simp [encodeBuckets,put,h,recovered,removed]
    · have hrev : e ≠ x := Ne.symm hx
      cases h : p.route e <;>
        simpa [encodeBuckets,put,h,recovered,removed,hx,hrev] using ih

def decode (carrier : List Edge) (r : Record) : List Edge :=
  carrier.filter (fun e => decide (e ∈ recovered r.data))

theorem filter_congr_on (xs : List Edge) (f g : Edge → Bool)
    (h : ∀ e ∈ xs, f e=g e) : xs.filter f=xs.filter g := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [List.filter_cons,he,ht]

/-- Exact inverse on canonical labelled graphs, represented by sublists of
one fixed original-pair carrier. Both plans and their indices may vary. -/
theorem reconstruct (carrier : List Edge) (g : Edge → Bool) (p : Plan) :
    decode carrier (encode p (carrier.filter g)) = carrier.filter g := by
  unfold decode encode
  apply filter_congr_on
  intro e hm
  have H := membership_preserved p (carrier.filter g) e
  rw [List.mem_filter] at H
  by_cases he : g e=true
  · have hh := H.mpr ⟨hm,he⟩
    simp [hh,he]
  · have hh : e ∉ recovered (encodeBuckets p (carrier.filter g)) := fun hx => he ((H.mp hx).2)
    cases hg : g e <;> simp [hg,hh] at he ⊢

theorem record_injection (carrier : List Edge) (g h : Edge → Bool) (p q : Plan)
    (eq : encode p (carrier.filter g) = encode q (carrier.filter h)) :
    carrier.filter g=carrier.filter h := by
  have hh := congrArg (decode carrier) eq
  rw [reconstruct, reconstruct] at hh
  exact hh

def IsMatching (xs : List SplitEdge) : Prop :=
  xs.Pairwise (fun e f => e.left≠f.left ∧ e.left≠f.right ∧ e.right≠f.left ∧ e.right≠f.right)

def endpointCapacity (p : Plan) (xs : List Edge) : Prop :=
  xs.Pairwise (fun e f => p.route e=.keep → p.route f=.keep →
    let x := split p e
    let y := split p f
    x.left≠y.left ∧ x.left≠y.right ∧ x.right≠y.left ∧ x.right≠y.right)

theorem matching_membership (p : Plan) (xs : List Edge) (m : SplitEdge) :
    m ∈ (encodeBuckets p xs).matching ↔ ∃ e ∈ xs, p.route e=.keep ∧ m=split p e := by
  induction xs with
  | nil => simp [encodeBuckets]
  | cons e es ih =>
    cases hr : p.route e <;> simp [encodeBuckets,put,hr,ih,List.mem_cons] <;> grind

theorem retained_is_matching (p : Plan) (xs : List Edge) (cap : endpointCapacity p xs) :
    IsMatching (encodeBuckets p xs).matching := by
  induction xs with
  | nil => simp [IsMatching,encodeBuckets]
  | cons e es ih =>
    have hcap := List.pairwise_cons.mp cap
    have ht := ih hcap.2
    cases hr : p.route e <;> try simpa [encodeBuckets,put,hr] using ht
    unfold IsMatching
    simp only [encodeBuckets,put,hr,List.pairwise_cons]
    refine ⟨?_,ht⟩
    intro m hm
    obtain ⟨f,hf,hkeep,rfl⟩ := (matching_membership p es m).mp hm
    exact hcap.1 f hf hr hkeep

def weight (w : Edge → Nat) : List Edge → Nat
  | [] => 1
  | e::es => w e*weight w es

theorem weight_append (w : Edge → Nat) (xs ys : List Edge) :
    weight w (xs++ys)=weight w xs*weight w ys := by
  induction xs with
  | nil => simp [weight]
  | cons e es ih => simp [weight,ih,Nat.mul_assoc]

/-- The matching weight evaluates each physical marked activity exactly once;
it does not use separate activities for the two port ends. -/
theorem exact_weight (w : Edge → Nat) (p : Plan) (xs : List Edge) :
    weight w (recovered (encodeBuckets p xs))=weight w xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have hz := congrArg (fun k => w e*k) ih
    cases hr : p.route e <;>
      simpa [encodeBuckets,put,hr,recovered,removed,weight_append,weight,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hz

theorem weight_cap (w : Edge → Nat) (xs : List Edge) (W : Nat) (hw : ∀ e, w e≤W) :
    weight w xs ≤ W^xs.length := by
  induction xs with
  | nil => simp [weight]
  | cons e es ih =>
    simpa [weight,Nat.pow_succ,Nat.mul_comm] using Nat.mul_le_mul (hw e) ih

/-- One record costs at most W per deleted selected edge. -/
theorem weighted_record_bound (w : Edge → Nat) (p : Plan) (xs : List Edge) (W D : Nat)
    (hW : 1≤W) (hw : ∀ e, w e≤W) (hd : (removed (encodeBuckets p xs)).length≤D) :
    weight w xs ≤ W^D * weight w ((encodeBuckets p xs).matching.map SplitEdge.physical) := by
  rw [←exact_weight w p xs]
  unfold recovered
  rw [weight_append]
  have hp : W^(removed (encodeBuckets p xs)).length≤W^D := Nat.pow_le_pow_right (by omega) hd
  exact Nat.mul_le_mul_right _ (Nat.le_trans (weight_cap _ _ _ hw) hp)

theorem distinct_records (carrier : List Edge) (choices : List ((Edge → Bool) × Plan))
    (hs : choices.Pairwise (fun a b => carrier.filter a.1≠carrier.filter b.1)) :
    (choices.map (fun a => encode a.2 (carrier.filter a.1))).Pairwise (fun a b => a≠b) := by
  rw [List.pairwise_map]
  apply hs.imp
  intro a b hd he
  exact hd (record_injection carrier a.1 b.1 a.2 b.2 he)

def retainedPhysical (p : Plan) (xs : List Edge) : List Edge :=
  (encodeBuckets p xs).matching.map SplitEdge.physical

/-- Sum over the encoded image: there is only one W^D loss per graph, not
one per port. The separate distinct-record theorem justifies counting this
image without collisions when the original canonical lists are distinct. -/
theorem finite_counting_transfer (carrier : List Edge) (family : List ((Edge → Bool) × Plan))
    (w : Edge → Nat) (W D : Nat) (hW : 1≤W) (hw : ∀ e, w e≤W)
    (hd : ∀ a ∈ family, (removed (encodeBuckets a.2 (carrier.filter a.1))).length≤D) :
    (family.map (fun a => weight w (carrier.filter a.1))).sum ≤
      W^D*(family.map (fun a => weight w (retainedPhysical a.2 (carrier.filter a.1)))).sum := by
  induction family with
  | nil => simp
  | cons a fam ih =>
    have hh := weighted_record_bound w a.2 (carrier.filter a.1) W D hW hw (hd a (by simp))
    have ht := ih (fun a ha => hd a (by simp [ha]))
    simpa [retainedPhysical,Nat.mul_add] using Nat.add_le_add hh ht

#print axioms OSP.TypicalK2tMarkedEncoding.finite_counting_transfer
#print axioms OSP.TypicalK2tMarkedEncoding.distinct_records
#print axioms OSP.TypicalK2tMarkedEncoding.record_injection
#print axioms OSP.TypicalK2tMarkedEncoding.retained_is_matching
#print axioms OSP.TypicalK2tMarkedEncoding.exact_weight
#print axioms OSP.TypicalK2tMarkedEncoding.weighted_record_bound

end OSP.TypicalK2tMarkedEncoding
