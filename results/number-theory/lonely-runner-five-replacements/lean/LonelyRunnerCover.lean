/- OSP Lonely Runner five-replacement proof: finite certificate semantics.
This checks the exact list-based branching algorithm, not the whole 4944-mask replay. -/
namespace OSP.LonelyRunner

universe u v

def covers {S : Type u} {T : Type v} (bad : S→T→Bool) (available : List S)
    (budget : Nat) (target : List T) : Prop :=
  ∃ use : List S, use.length ≤ budget ∧ (∀ s ∈ use, s ∈ available) ∧
    ∀ t ∈ target, ∃ s ∈ use, bad s t = true

def search {S : Type u} {T : Type v} (bad : S→T→Bool) (available : List S) :
    Nat → List T → Bool
  | _, [] => true
  | 0, _::_ => false
  | k+1, t::ts => available.any (fun s => bad s t && search bad available k
      (ts.filter (fun x => !(bad s x))))

private theorem split_mem {S : Type u} {s : S} {xs : List S} (hm : s ∈ xs) :
    ∃ l r, xs = l ++ s :: r := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst x; exact ⟨[],xs,rfl⟩
    · obtain ⟨l,r,he⟩ := ih h
      exact ⟨x::l,r,congrArg (List.cons x) he⟩

/-- Exact correctness of selected-time branching with the entire speed list
available in every child. Repetition need not be disallowed by the algorithm. -/
theorem search_correct {S : Type u} {T : Type v} (bad : S→T→Bool) (available : List S)
    (budget : Nat) (target : List T) :
    search bad available budget target = true ↔ covers bad available budget target := by
  induction budget generalizing target with
  | zero =>
    cases target with
    | nil =>
      refine ⟨fun _ => ⟨[],by simp,by simp,by simp⟩, fun _ => rfl⟩
    | cons t ts =>
      constructor
      · intro h; cases h
      · rintro ⟨use,hK,_,hu⟩
        obtain ⟨s,hm,_⟩ := hu t (by simp)
        cases use with
        | nil => simp at hm
        | cons x xs => simp at hK
  | succ k ih =>
    cases target with
    | nil =>
      refine ⟨fun _ => ⟨[],by simp,by simp,by simp⟩, fun _ => rfl⟩
    | cons t ts =>
      constructor
      · intro h
        rw [search, List.any_eq_true] at h
        obtain ⟨s,hs,htrue⟩ := h
        have ⟨hst,hchild⟩ := Bool.and_eq_true_iff.mp htrue
        obtain ⟨use,hK,hAvail,hCov⟩ := (ih _).mp hchild
        refine ⟨s::use, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hs
          · exact hAvail a ha
        · intro x hx
          by_cases hh : bad s x = true
          · exact ⟨s,by simp,hh⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hh hst)
            · have hk' : bad s x = false := Bool.eq_false_iff.mpr hh
              obtain ⟨a,ha,hb⟩ := hCov x (List.mem_filter.mpr ⟨hx,by simp [hk']⟩)
              exact ⟨a,by simp [ha],hb⟩
      · rintro ⟨use,hK,hAvail,hCov⟩
        obtain ⟨s,hs,hst⟩ := hCov t (by simp)
        have ha := hAvail s hs
        obtain ⟨l,r,he⟩ := split_mem hs
        rw [search,List.any_eq_true]
        refine ⟨s,ha,Bool.and_eq_true_iff.mpr ⟨hst,(ih _).mpr ?_⟩⟩
        refine ⟨l++r, ?_, ?_, ?_⟩
        · rw [he,List.length_append,List.length_cons] at hK
          simp only [List.length_append]; omega
        · intro a hm
          apply hAvail
          rw [he]
          rcases List.mem_append.mp hm with h | h
          · exact List.mem_append.mpr (Or.inl h)
          · exact List.mem_append.mpr (Or.inr (by simp [h]))
        · intro x hx
          have ⟨hxt,hnot⟩ := List.mem_filter.mp hx
          obtain ⟨a,ham,hab⟩ := hCov x (by simp [hxt])
          refine ⟨a, ?_, hab⟩
          rw [he] at ham
          rcases List.mem_append.mp ham with h | h
          · exact List.mem_append.mpr (Or.inl h)
          · rcases List.mem_cons.mp h with rfl | h
            · simp [hab] at hnot
            · exact List.mem_append.mpr (Or.inr h)

/-- Integer bad-time test, for t=a/q with q>0. Equality is NOT bad. -/
def badTime (v : Nat) (t : Nat × Nat) : Bool :=
  let r := (v*t.1)%t.2
  decide (16*min r (t.2-r) < t.2)

def goodTime (v : Nat) (t : Nat × Nat) : Prop :=
  t.2 ≤ 16*min ((v*t.1)%t.2) (t.2-(v*t.1)%t.2)

theorem bad_false_iff_good (v : Nat) (t : Nat × Nat) :
    badTime v t = false ↔ goodTime v t := by
  simp [badTime,goodTime,Nat.not_lt]

def survivors (baseline : List Nat) (times : List (Nat × Nat)) : List (Nat × Nat) :=
  times.filter fun t => !(baseline.any (fun v => badTime v t))

/-- Passing one reduced cover test proves the runner conclusion for every
allowable external replacement set, not just for one choice of replacements. -/
theorem good_time_of_no_cover (baseline pool : List Nat) (times : List (Nat × Nat))
    (budget : Nat) (checked : search badTime pool budget (survivors baseline times) = false)
    (extra : List Nat) (hcount : extra.length ≤ budget) (havail : ∀ v ∈ extra, v ∈ pool) :
    ∃ t ∈ times, ∀ v ∈ baseline ++ extra, goodTime v t := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hcov : covers badTime pool budget (survivors baseline times) := by
    refine ⟨extra,hcount,havail,?_⟩
    intro t ht
    have ⟨htimes,hbase⟩ := List.mem_filter.mp ht
    apply Classical.byContradiction
    intro he
    apply hnone
    refine ⟨t,htimes,?_⟩
    intro v hv
    apply (bad_false_iff_good v t).mp
    apply Bool.eq_false_iff.mpr
    intro hb
    rcases List.mem_append.mp hv with h | h
    · have he : baseline.any (fun v => badTime v t) = true := List.any_eq_true.mpr ⟨v,h,hb⟩
      simp [he] at hbase
    · exact he ⟨v,h,hb⟩
  have he := (search_correct badTime pool budget _).mpr hcov
  rw [checked] at he
  cases he

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.search_correct
#print axioms OSP.LonelyRunner.good_time_of_no_cover

namespace OSP.LonelyRunner

def original : List Nat := (List.range 15).map (fun v => v+1)
def externalSpeeds : List Nat := (List.range 241).map (fun v => v+16)
def kept (removed : List Nat) : List Nat := original.filter (fun v => !(removed.contains v))

/-- The exact input required from the 4944 deletion masks. The certificate
replay must discharge this hypothesis; it is not asserted here. -/
def FiveReplacementCertificate (times : List (Nat × Nat)) : Prop :=
  ∀ removed : List Nat, removed.Sublist original → removed.length ≤ 5 →
    search badTime externalSpeeds removed.length (survivors (kept removed) times) = false

/-- Complete finite reduction in the replacement-list formulation of the note.
The conclusion gives an actual test time with positive denominator. -/
theorem five_replacements_from_certificate (times : List (Nat × Nat))
    (hpos : ∀ t ∈ times, 0 < t.2) (cert : FiveReplacementCertificate times)
    (removed extra : List Nat) (hr : removed.Sublist original) (h5 : removed.length ≤ 5)
    (hk : extra.length ≤ removed.length) (hrange : ∀ v ∈ extra, 16 ≤ v ∧ v ≤ 256) :
    ∃ t ∈ times, 0 < t.2 ∧ ∀ v ∈ kept removed ++ extra, goodTime v t := by
  have hA : ∀ v ∈ extra, v ∈ externalSpeeds := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := hrange v hv
    refine List.mem_map.mpr ⟨v-16, ?_, by omega⟩
    exact List.mem_range.mpr (by omega)
  obtain ⟨t,ht,hgood⟩ := good_time_of_no_cover _ _ times _ (cert removed hr h5) extra hk hA
  exact ⟨t,ht,hpos t ht,hgood⟩

/-- A small executable regression at the exact boundary 1/16: a runner at
speed 1 is not classified as bad at time 1/16. -/
example : badTime 1 (1,16) = false := by decide

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.five_replacements_from_certificate
