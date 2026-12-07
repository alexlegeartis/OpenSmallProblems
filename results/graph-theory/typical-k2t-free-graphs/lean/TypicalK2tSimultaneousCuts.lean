import Init

namespace OSP.TypicalK2tSimultaneousCuts

abbrev Graph := List (Nat × Nat)

/-- Labels 0/1 encode an internal set. Labels 0/1/2 encode outside/A/B for
an ordered disjoint cut. -/
def words (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range k).flatMap (fun j => (words k n).map (j::·))

theorem flatmap_const_length {A B : Type} (xs : List A) (f : A → List B) (m : Nat)
    (h : ∀ a, (f a).length=m) : (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem words_length (k n : Nat) : (words k n).length=k^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.range k).flatMap (fun j => (words k n).map (j::·))).length=k^(n+1)
    rw [flatmap_const_length _ _ ((words k n).length) (by simp), List.length_range, ih, Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem words_complete (k : Nat) (l : List Nat) (h : ∀ j ∈ l, j<k) :
    l ∈ words k l.length := by
  induction l with
  | nil => simp [words]
  | cons j l ih =>
    have hj := h j (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨l,ht,rfl⟩⟩

inductive Test where
  | internal (labels : List Nat)
  | cut (labels : List Nat)

def tests (n : Nat) : List Test :=
  (words 2 n).map Test.internal ++ (words 3 n).map Test.cut

theorem tests_length (n : Nat) : (tests n).length=2^n+3^n := by
  simp [tests,words_length]

theorem test_coverage (n : Nat) (w : List Nat) (hn : w.length=n) :
    ((∀ j ∈ w, j<2) → Test.internal w ∈ tests n) ∧
      ((∀ j ∈ w, j<3) → Test.cut w ∈ tests n) := by
  constructor
  · intro h
    have hm := words_complete 2 w h
    rw [hn] at hm
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w,hm,rfl⟩))
  · intro h
    have hm := words_complete 3 w h
    rw [hn] at hm
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w,hm,rfl⟩))

def label (xs : List Nat) (v : Nat) := xs.getD v 0

def markedEdge : Test → Nat × Nat → Bool
  | .internal xs, (u,v) => label xs u == 1 && label xs v == 1
  | .cut xs, (u,v) => (label xs u == 1 && label xs v == 2) ||
      (label xs u == 2 && label xs v == 1)

def score (τ : Test) (G : Graph) : Nat := (G.filter (markedEdge τ)).length

def total {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a::as => f a+total f as

def count {A : Type} (f : A → Bool) (xs : List A) : Nat :=
  total (fun a => if f a then 1 else 0) xs

theorem total_mono {A : Type} (f g : A → Nat) (xs : List A) (h : ∀ a ∈ xs, f a ≤ g a) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem total_zero {A : Type} (xs : List A) : total (fun _ => 0) xs=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [total,ih]

theorem total_mul {A : Type} (f : A → Nat) (xs : List A) (r : Nat) :
    total (fun a => r*f a) xs = r*total f xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,Nat.mul_add]

theorem count_or {A : Type} (f g : A → Bool) (xs : List A) :
    count (fun a => f a || g a) xs ≤ count f xs+count g xs := by
  induction xs with
  | nil => simp [count,total]
  | cons a xs ih =>
    unfold count at *
    simp only [total]
    have head (x y : Bool) : (if x || y then 1 else 0) ≤
        (if x then 1 else 0)+(if y then 1 else 0) := by cases x <;> cases y <;> decide
    have hh := head (f a) (g a)
    dsimp at ih
    omega

/-- Common-denominator weight for the rational tilt q=a/b (a≥b>0). -/
def scaledPower (a b cap j : Nat) : Nat := a^j*b^(cap-j)

theorem scaled_mono (a b cap s t : Nat) (hab : b≤a) (hst : s≤t) (htc : t≤cap) :
    scaledPower a b cap s ≤ scaledPower a b cap t := by
  let d := t-s
  have h1 : s+d=t := by dsimp [d]; omega
  have h2 : cap-t+d=cap-s := by dsimp [d]; omega
  have hA : a^s*a^d=a^t := by rw [←Nat.pow_add,h1]
  have hB : b^(cap-t)*b^d=b^(cap-s) := by rw [←Nat.pow_add,h2]
  calc
    scaledPower a b cap s = (a^s*b^(cap-t))*b^d := by
      unfold scaledPower
      rw [Nat.mul_assoc,hB]
    _ ≤ (a^s*b^(cap-t))*a^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab d)
    _ = scaledPower a b cap t := by
      have he : (a^s*b^(cap-t))*a^d=(a^s*a^d)*b^(cap-t) := by ac_rfl
      rw [he,hA]
      rfl

/-- Exponential Markov on an exact finite uniform sample, in cleared form. -/
theorem tilt_upper {A : Type} (xs : List A) (s : A → Nat) (a b cap t num den : Nat)
    (hb : 0<b) (hab : b≤a) (hc : ∀ x ∈ xs, s x≤cap)
    (pressure : den*total (fun x => scaledPower a b cap (s x)) xs ≤
      num*xs.length*scaledPower a b cap t) :
    den*count (fun x => decide (t≤s x)) xs ≤ num*xs.length := by
  let w := scaledPower a b cap t
  have hp : ∀ x ∈ xs, w*(if decide (t≤s x) then 1 else 0) ≤ scaledPower a b cap (s x) := by
    intro x hx
    by_cases h : t≤s x
    · simpa [h,w] using scaled_mono a b cap t (s x) hab h (hc x hx)
    · simp [h]
  have hs := total_mono _ _ xs hp
  rw [total_mul] at hs
  change w*count (fun x => decide (t≤s x)) xs ≤ _ at hs
  have hr := Nat.le_trans (Nat.mul_le_mul_left den hs) pressure
  have hr' : w*(den*count (fun x => decide (t≤s x)) xs) ≤ w*(num*xs.length) := by
    simpa [←show scaledPower a b cap t=w by rfl, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hr
  have hw : 0<w := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hb)
  exact Nat.le_of_mul_le_mul_left hr' hw

theorem count_congr {A : Type} (xs : List A) (f g : A → Bool)
    (h : ∀ a ∈ xs, f a=g a) : count f xs=count g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    unfold count at ht ⊢
    simp only [total,ha,ht]

/-- Use the complementary exponent for the negative tilt. -/
theorem tilt_lower {A : Type} (xs : List A) (s : A → Nat) (a b cap t num den : Nat)
    (hb : 0<b) (hab : b≤a) (htt : t≤cap) (hs : ∀ x ∈ xs, s x≤cap)
    (pressure : den*total (fun x => scaledPower a b cap (cap-s x)) xs ≤
      num*xs.length*scaledPower a b cap (cap-t)) :
    den*count (fun x => decide (s x≤t)) xs ≤ num*xs.length := by
  have hh := tilt_upper xs (fun x => cap-s x) a b cap (cap-t) num den hb hab (by intro; omega) pressure
  rw [count_congr xs (fun x => decide (s x≤t)) (fun x => decide (cap-t≤cap-s x))]
  · exact hh
  · intro x hx
    have hc := hs x hx
    by_cases h : s x≤t
    · have h' : cap-t≤cap-s x := by omega
      simp [h,h']
    · have h' : ¬ cap-t≤cap-s x := by omega
      simp [h,h']

/-- A lower exclusion at threshold zero is empty even when there are empty
sets or cuts. This avoids assuming impossible lower-tail pressure there. -/
theorem tilt_lower_strict {A : Type} (xs : List A) (s : A → Nat) (a b cap t num den : Nat)
    (hb : 0<b) (hab : b≤a) (htt : t≤cap+1) (hs : ∀ x ∈ xs, s x≤cap)
    (pressure : 0<t → den*total (fun x => scaledPower a b cap (cap-s x)) xs ≤
      num*xs.length*scaledPower a b cap (cap-(t-1))) :
    den*count (fun x => decide (s x<t)) xs ≤ num*xs.length := by
  by_cases hz : t=0
  · subst t
    have hh : count (fun x => decide (s x<0)) xs=0 := by
      simpa [count] using total_zero xs
    rw [hh]
    simp
  · have hp := tilt_lower xs s a b cap (t-1) num den hb hab (by omega) hs (pressure (by omega))
    rw [count_congr xs (fun x => decide (s x<t)) (fun x => decide (s x≤t-1))]
    · exact hp
    · intro x _
      by_cases h : s x<t
      · have h' : s x≤t-1 := by omega
        simp [h,h']
      · have h' : ¬ s x≤t-1 := by omega
        simp [h,h']

def bothBad (lower upper : Test → Nat) (τ : Test) (G : Graph) : Bool :=
  decide (score τ G<lower τ) || decide (upper τ≤score τ G)

def anyBad {A T : Type} (marks : List T) (bad : T → A → Bool) (a : A) : Bool :=
  marks.any (fun t => bad t a)

theorem union_bound {A T : Type} (xs : List A) (marks : List T) (bad : T → A → Bool)
    (num den : Nat) (h : ∀ t ∈ marks, den*count (bad t) xs ≤ num) :
    den*count (anyBad marks bad) xs ≤ marks.length*num := by
  induction marks with
  | nil =>
    have hz : count (anyBad ([] : List T) bad) xs=0 := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [count,anyBad,total] at ih ⊢; exact ih
    simp [hz]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih (fun j hj => h j (by simp [hj]))
    have hc := Nat.mul_le_mul_left den (count_or (bad t) (anyBad ts bad) xs)
    rw [Nat.mul_add] at hc
    change den*count (fun a => bad t a || anyBad ts bad a) xs ≤ (t::ts).length*num
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.le_trans hc (Nat.add_le_add ht hs)

/-- Simultaneous integral form of the note's final edge-mark inference.
All that is assumed about the graph family is the normalized positive and
negative marked partition-function bound at the requested thresholds. -/
theorem simultaneous_cuts (n a b cap num den : Nat) (gs : List Graph)
    (lower upper : Test → Nat) (hb : 0<b) (hab : b≤a)
    (hs : ∀ τ ∈ tests n, lower τ≤cap+1 ∧ ∀ G ∈ gs, score τ G≤cap)
    (pplus : ∀ τ ∈ tests n,
      den*total (fun G => scaledPower a b cap (score τ G)) gs ≤ num*gs.length*scaledPower a b cap (upper τ))
    (pminus : ∀ τ ∈ tests n, 0<lower τ →
      den*total (fun G => scaledPower a b cap (cap-score τ G)) gs ≤ num*gs.length*scaledPower a b cap (cap-(lower τ-1))) :
    den*count (anyBad (tests n) (bothBad lower upper)) gs ≤
      (2^n+3^n)*(2*num*gs.length) := by
  rw [←tests_length]
  apply union_bound
  intro τ ht
  have h₁ := tilt_upper gs (score τ) a b cap (upper τ) num den hb hab (hs τ ht).2 (pplus τ ht)
  have h₂ := tilt_lower_strict gs (score τ) a b cap (lower τ) num den hb hab
    (hs τ ht).1 (hs τ ht).2 (pminus τ ht)
  have hsum := Nat.mul_le_mul_left den
    (count_or (fun G => decide (score τ G<lower τ)) (fun G => decide (upper τ≤score τ G)) gs)
  rw [Nat.mul_add] at hsum
  have he : num*gs.length+num*gs.length=2*num*gs.length := by
    rw [←Nat.add_mul,Nat.two_mul]
  exact Nat.le_trans hsum (he ▸ Nat.add_le_add h₂ h₁)

theorem cut_union_cost (n : Nat) : 2*(2^n+3^n) ≤ 2^(2*n+2) := by
  have h₁ : 2^n ≤ 4^n := Nat.pow_le_pow_left (by decide) n
  have h₂ : 3^n ≤ 4^n := Nat.pow_le_pow_left (by decide) n
  have h₃ : (4:Nat)^n=2^(2*n) := by rw [Nat.pow_mul]
  rw [Nat.pow_add,←h₃]
  omega

/-- If the individual weighted-pressure ratios give budget 2^-(2n+2+k),
the probability of ANY bad marked cut or internal set is ≤2^-k. -/
theorem simultaneous_dyadic_transfer (n a b cap k : Nat) (gs : List Graph)
    (lower upper : Test → Nat) (hb : 0<b) (hab : b≤a)
    (hs : ∀ τ ∈ tests n, lower τ≤cap+1 ∧ ∀ G ∈ gs, score τ G≤cap)
    (pplus : ∀ τ ∈ tests n, 2^(2*n+2+k)*total (fun G => scaledPower a b cap (score τ G)) gs ≤
      gs.length*scaledPower a b cap (upper τ))
    (pminus : ∀ τ ∈ tests n, 0<lower τ → 2^(2*n+2+k)*total (fun G => scaledPower a b cap (cap-score τ G)) gs ≤
      gs.length*scaledPower a b cap (cap-(lower τ-1))) :
    2^k*count (anyBad (tests n) (bothBad lower upper)) gs ≤ gs.length := by
  have hp := simultaneous_cuts n a b cap 1 (2^(2*n+2+k)) gs lower upper hb hab hs
    (by simpa using pplus) (by simpa using pminus)
  have hc := Nat.mul_le_mul_right gs.length (cut_union_cost n)
  have hc' : (2^n+3^n)*(2*1*gs.length) ≤ 2^(2*n+2)*gs.length := by
    calc
      _ = (2*(2^n+3^n))*gs.length := by rw [Nat.mul_one]; ac_rfl
      _ ≤ _ := hc
  have hh := Nat.le_trans hp hc'
  rw [Nat.pow_add] at hh
  have hh' : 2^(2*n+2)*(2^k*count (anyBad (tests n) (bothBad lower upper)) gs) ≤
      2^(2*n+2)*gs.length := by simpa only [Nat.mul_assoc] using hh
  exact Nat.le_of_mul_le_mul_left hh' (Nat.pow_pos (by decide))

#print axioms OSP.TypicalK2tSimultaneousCuts.simultaneous_dyadic_transfer
#print axioms OSP.TypicalK2tSimultaneousCuts.test_coverage
#print axioms OSP.TypicalK2tSimultaneousCuts.tilt_lower
#print axioms OSP.TypicalK2tSimultaneousCuts.simultaneous_cuts

end OSP.TypicalK2tSimultaneousCuts
