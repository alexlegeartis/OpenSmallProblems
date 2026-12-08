import ThrackleWeights
import ThrackleBoundaryLocal

namespace OSP.Thrackle
open scoped BigOperators

section Cycle
variable {d : ℕ} [NeZero d] (p : ZMod d → Bool)

def markSet : Finset (ZMod d) := Finset.univ.filter (fun j => p j = true)
def riseSet : Finset (ZMod d) := Finset.univ.filter (fun j => p j = true ∧ p (j-1) = false)
def fallSet : Finset (ZMod d) := Finset.univ.filter (fun j => p j = false ∧ p (j-1) = true)
def transitionSet : Finset (ZMod d) := Finset.univ.filter (fun j => p j ≠ p (j-1))

theorem transition_count : (transitionSet p).card = 2*(riseSet p).card := by
  have hn : Disjoint (riseSet p) (fallSet p) := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact Bool.noConfusion ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  have he : transitionSet p = riseSet p ∪ fallSet p := by
    ext x
    cases h : p x <;> cases h' : p (x-1) <;> simp [transitionSet,riseSet,fallSet,h,h']
  have hpair (j : ZMod d) :
      ((if p j = true then 1 else 0) : ℤ) + (if j ∈ fallSet p then 1 else 0) =
      (if p (j-1) = true then 1 else 0) + (if j ∈ riseSet p then 1 else 0) := by
    cases h : p j <;> cases h' : p (j-1) <;> simp [riseSet,fallSet,h,h']
  have hmod : (∑ j : ZMod d, if p (j-1) = true then (1:ℤ) else 0) =
    ∑ j : ZMod d, if p j = true then (1:ℤ) else 0 := by
    let e : ZMod d ≃ ZMod d := ⟨fun j => j-1,fun j => j+1,by intro j; simp,by intro j; simp⟩
    exact Equiv.sum_comp e (fun j => if p j = true then 1 else 0)
  have hs : (∑ j : ZMod d, (((if p j = true then 1 else 0) : ℤ) +
      (if j ∈ fallSet p then 1 else 0))) =
    ∑ j : ZMod d, ((if p (j-1) = true then (1:ℤ) else 0) +
      (if j ∈ riseSet p then 1 else 0)) := by
    exact Finset.sum_congr rfl (fun j _ => hpair j)
  simp only [Finset.sum_add_distrib,hmod,add_right_inj] at hs
  have hsum (A : Finset (ZMod d)) :
      (∑ j : ZMod d, (if j ∈ A then (1:ℤ) else 0)) = (A.card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum,hsum] at hs
  rw [he,Finset.card_union_of_disjoint hn]
  omega

theorem rise_nonempty (hp : ∃ j, p j = true) (hn : ∃ j, p j = false) :
    (riseSet p).Nonempty := by
  by_contra h
  have hprev (j : ZMod d) (hj : p j = true) : p (j-1) = true := by
    cases hs : p (j-1)
    · exact (h ⟨j,by simp [riseSet,hj,hs]⟩).elim
    · rfl
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hn
  have hk (k : ℕ) : p (x-(k : ZMod d)) = true := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      simpa [Nat.cast_succ,sub_add_eq_sub_sub] using hprev (x-(k : ZMod d)) ih
  have hh := hk (x-y).val
  rw [ZMod.natCast_zmod_val,sub_sub_cancel] at hh
  rw [hy] at hh
  contradiction

theorem marked_le_transition
    (h : ∀ j, ¬ (p j = true ∧ p (j-1) = true ∧ p ((j-1)-1) = true)) :
    (markSet p).card ≤ (transitionSet p).card := by
  let e : ZMod d ↪ ZMod d := ⟨fun j => j+1, fun _ _ hh => add_right_cancel hh⟩
  have hs : markSet p ⊆ riseSet p ∪ (riseSet p).map e := by
    intro j hj
    have hpj : p j = true := by simpa [markSet] using hj
    cases hb : p (j-1)
    · exact Finset.mem_union_left _ (by simp [riseSet,hpj,hb])
    · have hb' : p ((j-1)-1) = false := by
        cases hn : p ((j-1)-1)
        · rfl
        · exact (h j ⟨hpj,hb,hn⟩).elim
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨j-1,by simp [riseSet,hb,hb'],by change j-1+1=j; simp⟩
  have hcard := Finset.card_le_card hs
  have hmax := Finset.card_union_le (riseSet p) ((riseSet p).map e)
  rw [Finset.card_map] at hmax
  rw [transition_count]
  omega

/-- Transitions on a cyclic binary word occur in pairs; if runs have length
at most two, there are at least as many transitions as marked positions. -/
theorem transitions_twelve_needed (ho : (markSet p).card < 6)
    (h : ∀ j, ¬ (p j = true ∧ p (j-1) = true ∧ p ((j-1)-1) = true)) :
    twelveTransitions (markSet p).card ≤ (transitionSet p).card := by
  have hl := marked_le_transition p h
  have he := transition_count p
  have hb : (markSet p).card = 0 ∨ (markSet p).card = 1 ∨ (markSet p).card = 2 ∨
      (markSet p).card = 3 ∨ (markSet p).card = 4 ∨ (markSet p).card = 5 := by omega
  rcases hb with hh|hh|hh|hh|hh|hh
  · norm_num [hh,twelveTransitions]
  · norm_num [hh,twelveTransitions]; exact_mod_cast (show 2 ≤ (transitionSet p).card by omega)
  · norm_num [hh,twelveTransitions]; exact_mod_cast (show 2 ≤ (transitionSet p).card by omega)
  · norm_num [hh,twelveTransitions]; exact_mod_cast (show 4 ≤ (transitionSet p).card by omega)
  · norm_num [hh,twelveTransitions]; exact_mod_cast (show 4 ≤ (transitionSet p).card by omega)
  · norm_num [hh,twelveTransitions]; exact_mod_cast (show 6 ≤ (transitionSet p).card by omega)
end Cycle

namespace Ribbon
variable {V E F : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {G : PlaneGraph V E} (R : Ribbon G F)

theorem faceQ_with_disjoint_zero_half [Fintype F] (f : F) (hf : 12 ≤ R.len f)
    (Z B : Finset (ZMod (R.len f))) (hd : Disjoint Z B)
    (hzero : ∀ j ∈ Z, R.angleWeight ⟨f,j⟩ = 0)
    (hhalf : ∀ j ∈ B, R.angleWeight ⟨f,j⟩ ≤ 1/2) :
    R.faceQ f ≤ (R.len f : ℚ) - Z.card - (B.card : ℚ)/2 := by
  classical
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  have h (j : ZMod (R.len f)) : R.angleWeight ⟨f,j⟩ ≤
      1 - (if j ∈ Z then (1:ℚ) else 0) - (if j ∈ B then (1/2:ℚ) else 0) := by
    by_cases hZ : j ∈ Z
    · have hB : j ∉ B := fun hj => Finset.disjoint_left.mp hd hZ hj
      simp [hZ,hB,hzero _ hZ]
    · by_cases hB : j ∈ B
      · norm_num [hZ,hB]
        exact hhalf _ hB
      · simpa [hZ,hB] using R.angleWeight_le_one ⟨f,j⟩ hf
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  have hsum (S : Finset (ZMod (R.len f))) (q : ℚ) :
      (∑ j : ZMod (R.len f), if j ∈ S then q else 0) = (S.card : ℚ)*q := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  unfold faceQ
  simpa [Finset.sum_sub_distrib,hsum,ZMod.card,div_eq_mul_inv] using ht

def IsTransition (f : F) (p : F → Bool) (j : ZMod (R.len f)) : Prop :=
  p (R.opposite ⟨f,j⟩) ≠ p (R.opposite ⟨f,j-1⟩)

theorem transition_angle_zero [Fintype F] (f : F) (p : F → Bool)
    (hnotself : ∀ j : ZMod (R.len f), R.opposite ⟨f,j⟩ ≠ f)
    (j : ZMod (R.len f)) (h : R.IsTransition f p j) :
    R.angleWeight ⟨f,j⟩ = 0 := by
  apply R.angleWeight_zero
  intro hh
  have he := R.degree_two_other_sides_same_face ⟨f,j⟩ hh ⟨hnotself (j-1),hnotself j⟩
  exact h (congrArg p he.symm)

noncomputable def sharedSides (f g : F) : ℕ :=
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  (Finset.univ.filter fun j : ZMod (R.len f) => R.opposite ⟨f,j⟩ = g).card

theorem adjacent_oct_sides_same (sep : OctagonsSeparated R) (f : F)
    (j : ZMod (R.len f)) (h₁ : R.IsOctagon (R.opposite ⟨f,j⟩))
    (h₂ : R.IsOctagon (R.opposite ⟨f,j-1⟩)) :
    R.opposite ⟨f,j⟩ = R.opposite ⟨f,j-1⟩ := by
  by_contra hn
  let v := R.vertex f j
  have hI : G.Incident v (R.edgeAt ⟨f,j⟩) :=
    secEdge_incident (corner_of_occurrence_at (t := ⟨f,j⟩) (Or.inl rfl))
  have hJ : G.Incident v (R.edgeAt ⟨f,j-1⟩) :=
    secEdge_incident (corner_of_occurrence_at (t := ⟨f,j⟩) (Or.inr rfl))
  obtain ⟨⟨a,k⟩,ha,hv,_⟩ := R.corner_of_opposite_side ⟨f,j⟩ v hI
  obtain ⟨⟨b,l⟩,hb,hw,_⟩ := R.corner_of_opposite_side ⟨f,j-1⟩ v hJ
  have ha' : a = R.opposite ⟨f,j⟩ := ha
  have hb' : b = R.opposite ⟨f,j-1⟩ := hb
  subst a
  subst b
  exact (sep _ _ h₁ h₂ hn v v ⟨k,hv⟩ ⟨l,hw⟩).1 rfl

theorem twelve_octagon_no_three (sep : OctagonsSeparated R) (f : F) (h12 : R.len f = 12)
    (hshared : ∀ g, R.IsOctagon g → R.sharedSides f g ≤ 2)
    (j : ZMod (R.len f)) :
    ¬(R.IsOctagon (R.opposite ⟨f,j⟩) ∧ R.IsOctagon (R.opposite ⟨f,j-1⟩) ∧
      R.IsOctagon (R.opposite ⟨f,(j-1)-1⟩)) := by
  classical
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  rintro ⟨h₁,h₂,h₃⟩
  let g := R.opposite ⟨f,j⟩
  have hL : R.opposite ⟨f,j-1⟩ = g := (R.adjacent_oct_sides_same sep f j h₁ h₂).symm
  have hLL : R.opposite ⟨f,j-1-1⟩ = g :=
    (R.adjacent_oct_sides_same sep f (j-1) h₂ h₃).symm.trans hL
  let K : Finset (ZMod (R.len f)) := {j,j-1,j-1-1}
  have hK : K.card = 3 := by
    have hdep (n : ℕ) (hn : n = 12) (x : ZMod n) :
        ({x,x-1,x-1-1} : Finset (ZMod n)).card = 3 := by
      subst n
      fin_cases x <;> decide
    exact hdep _ h12 _
  have hsubset : K ⊆ Finset.univ.filter (fun a : ZMod (R.len f) => R.opposite ⟨f,a⟩ = g) := by
    intro a ha
    change a ∈ {j,j-1,j-1-1} at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [g,hL,hLL]
  have hb := Finset.card_le_card hsubset
  have hb' : K.card ≤ R.sharedSides f g := hb
  have hc := hshared g h₁
  omega

theorem no_self_opposite_of_edge_injective (f : F)
    (hi : Function.Injective (R.edge f)) (j : ZMod (R.len f)) :
    R.opposite ⟨f,j⟩ ≠ f := by
  intro he
  let s : R.Side := ⟨f,j⟩
  cases hother : R.other s with
  | mk g k =>
    have hg : g = f := (congrArg Sigma.fst hother).symm.trans he
    subst g
    have hc : R.edgeAt (R.other s) = R.edgeAt s :=
      (R.other_edge_fiber _ _).mpr (Or.inr rfl)
    rw [hother] at hc
    have hk : k = j := hi hc
    subst k
    exact R.other_fixed_free s hother

theorem twelve_face_transition_set [Fintype F] (sep : OctagonsSeparated R) (f : F)
    (h12 : R.len f = 12) (ho : R.octSides f < 6)
    (hshared : ∀ g, R.IsOctagon g → R.sharedSides f g ≤ 2)
    (hno : ∀ j : ZMod (R.len f), R.opposite ⟨f,j⟩ ≠ f) :
    ∃ Z : Finset (ZMod (R.len f)),
    twelveTransitions (R.octSides f) ≤ (Z.card : ℚ) ∧
    (∀ j ∈ Z, R.angleWeight ⟨f,j⟩ = 0) ∧
    (∀ j ∈ Z, R.IsOctagon (R.opposite ⟨f,j⟩) ∨ R.IsOctagon (R.opposite ⟨f,j-1⟩)) := by
  classical
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  let p (g : F) := decide (R.len g = 8)
  let P (j : ZMod (R.len f)) := p (R.opposite ⟨f,j⟩)
  have hEq : (markSet P).card = R.octSides f := by
    unfold markSet octSides attachedSides
    congr 1
    ext j
    constructor
    · intro hj
      have h₁ : P j = true := (Finset.mem_filter.mp hj).2
      have h₂ : R.len (R.opposite ⟨f,j⟩) = 8 := of_decide_eq_true h₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩
    · intro hj
      have h₁ : R.len (R.opposite ⟨f,j⟩) = 8 := (Finset.mem_filter.mp hj).2
      have h₂ : P j = true := decide_eq_true h₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩
  have hthree (j : ZMod (R.len f)) :
      ¬(P j = true ∧ P (j-1) = true ∧ P ((j-1)-1) = true) := by
    simpa [P,p,IsOctagon] using R.twelve_octagon_no_three sep f h12 hshared j
  have hb := transitions_twelve_needed P (hEq ▸ ho) hthree
  rw [hEq] at hb
  refine ⟨transitionSet P,hb,?_,?_⟩
  · intro j hj
    have ht : R.IsTransition f p j := (Finset.mem_filter.mp hj).2
    exact R.transition_angle_zero f p hno j ht
  · intro j hj
    have ht : P j ≠ P (j-1) := (Finset.mem_filter.mp hj).2
    cases h1 : P j <;> cases h2 : P (j-1)
    · exact (ht (h1.trans h2.symm)).elim
    · exact Or.inr (by simpa [P,p,IsOctagon] using h2)
    · exact Or.inl (by simpa [P,p,IsOctagon] using h1)
    · exact (ht (h1.trans h2.symm)).elim

theorem at_least_two_face_transitions [Fintype F] (f : F) (p : F → Bool)
    (hyes : ∃ j : ZMod (R.len f), p (R.opposite ⟨f,j⟩) = true)
    (hnot : ∃ j : ZMod (R.len f), p (R.opposite ⟨f,j⟩) = false)
    (hno : ∀ j : ZMod (R.len f), R.opposite ⟨f,j⟩ ≠ f) :
    ∃ Z : Finset (ZMod (R.len f)), 2 ≤ Z.card ∧
      (∀ j ∈ Z, R.angleWeight ⟨f,j⟩ = 0) := by
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  let P (j : ZMod (R.len f)) := p (R.opposite ⟨f,j⟩)
  refine ⟨transitionSet P,?_,?_⟩
  · have hr := Finset.card_pos.mpr (rise_nonempty P hyes hnot)
    rw [transition_count]
    omega
  · intro j hj
    exact R.transition_angle_zero f p hno j (Finset.mem_filter.mp hj).2

theorem Q_twelve_refined [Fintype F] (sep : OctagonsSeparated R)
    (f : F) (h12 : R.len f = 12) (ho : R.octSides f < 6)
    (hshared : ∀ g, R.IsOctagon g → R.sharedSides f g ≤ 2)
    (hno : ∀ j : ZMod (R.len f), R.opposite ⟨f,j⟩ ≠ f)
    (B : Finset (ZMod (R.len f)))
    (hB : ∀ j ∈ B, ¬ R.IsOctagon (R.opposite ⟨f,j⟩) ∧
      ¬ R.IsOctagon (R.opposite ⟨f,j-1⟩))
    (hw : ∀ j ∈ B, R.angleWeight ⟨f,j⟩ ≤ 1/2) :
    R.faceQ f ≤ 12 - twelveTransitions (R.octSides f) - (B.card : ℚ)/2 := by
  obtain ⟨Z,hZ,hzero,hmarks⟩ := R.twelve_face_transition_set sep f h12 ho hshared hno
  have hd : Disjoint Z B := by
    rw [Finset.disjoint_left]
    intro j hz hb
    exact (hmarks j hz).elim (hB j hb).1 (hB j hb).2
  have hx := R.faceQ_with_disjoint_zero_half f (by omega) Z B hd hzero hw
  have h12Q : (R.len f : ℚ) = 12 := by exact_mod_cast h12
  linarith

theorem Q_fourteen_exceptional [Fintype F] (f : F) (hf : R.len f = 14)
    (hh : R.hexSides f = 2) (ho : R.octSides f = 4)
    (hno : ∀ j : ZMod (R.len f), R.opposite ⟨f,j⟩ ≠ f) : R.faceQ f ≤ 12 := by
  classical
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  let p (g : F) := decide (R.len g = 6 ∨ R.len g = 8)
  let P (j : ZMod (R.len f)) := p (R.opposite ⟨f,j⟩)
  let X := Finset.univ.filter (fun j : ZMod (R.len f) => R.len (R.opposite ⟨f,j⟩) = 6)
  let Y := Finset.univ.filter (fun j : ZMod (R.len f) => R.len (R.opposite ⟨f,j⟩) = 8)
  have hXY : markSet P = X ∪ Y := by
    ext j
    simp [markSet,P,p,X,Y,Finset.mem_filter]
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro j hx hy
    exact (by decide : (6 : ℕ) ≠ 8) ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hcard : (markSet P).card = 6 := by
    rw [hXY,Finset.card_union_of_disjoint hdis]
    change R.hexSides f + R.octSides f = 6
    rw [hh,ho]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (markSet P).card by omega)
  have hyes : ∃ j : ZMod (R.len f), P j = true := ⟨j,(Finset.mem_filter.mp hj).2⟩
  have hnot : ∃ j : ZMod (R.len f), P j = false := by
    by_contra! h
    have heq : markSet P = (Finset.univ : Finset (ZMod (R.len f))) := by
      ext j
      simp [markSet, Bool.eq_true_of_not_eq_false (h j)]
    have hz : (markSet P).card = 14 := by rw [heq,Finset.card_univ,ZMod.card,hf]
    omega
  obtain ⟨Z,hZ,hzero⟩ := R.at_least_two_face_transitions f p hyes hnot hno
  have hx := R.faceQ_with_disjoint_zero_half f (by omega) Z ∅ (by simp) hzero (by simp)
  have hz : (2:ℚ) ≤ Z.card := by exact_mod_cast hZ
  have hfQ : (R.len f : ℚ) = 14 := by exact_mod_cast hf
  simp only [Finset.card_empty,Nat.cast_zero,zero_div,sub_zero] at hx
  linarith

#print axioms OSP.Thrackle.Ribbon.twelve_face_transition_set
end Ribbon
end OSP.Thrackle
