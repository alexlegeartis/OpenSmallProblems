import BorsukSevenXCoreBox
namespace OSP.Borsuk

structure CoreSegment where
  lo : ℚ
  hi : ℚ

structure CoreBounds where
  a : CoreSegment
  e : CoreSegment
  b : CoreSegment
  f : CoreSegment

structure CoreJCert where
  U : ℚ
  L : ℚ
  J : ℚ

inductive CoreVar where | a | e | b | f

inductive CoreTree where
  | leaf (x y : CoreJCert)
  | split (x : CoreVar) (m : ℚ) (lo hi : CoreTree)

def CoreSegment.holds (B : CoreSegment) (x : ℝ) :=
  (B.lo:ℝ) ≤ x ∧ x ≤ (B.hi:ℝ)

def CoreBounds.holds (B : CoreBounds) (a e b f : ℝ) :=
  B.a.holds a ∧ B.e.holds e ∧ B.b.holds b ∧ B.f.holds f

def cutCore (B : CoreBounds) (k : CoreVar) (m : ℚ) (left : Bool) : CoreBounds :=
  let cut (S : CoreSegment) : CoreSegment :=
    if left then ⟨S.lo,m⟩ else ⟨m,S.hi⟩
  match k with
  | .a => {B with a := cut B.a}
  | .e => {B with e := cut B.e}
  | .b => {B with b := cut B.b}
  | .f => {B with f := cut B.f}

def CoreJGood (A E : CoreSegment) (c : CoreJCert) : Prop :=
  0 ≤ A.lo ∧ 0 ≤ E.lo ∧ 0 ≤ c.U ∧ 0 ≤ c.L ∧
  (84/125 ≤ c.U ∨ 1-A.lo^2-4*E.lo^2 ≤ c.U^2) ∧
  (c.L=0 ∨ c.L^2 ≤ 1-A.hi^2-3*E.hi^2-c.U^2) ∧
  (c.J ≤ E.lo-c.U ∨ c.J ≤ c.L-c.U)

instance (A E : CoreSegment) (c : CoreJCert) : Decidable (CoreJGood A E c) := by
  unfold CoreJGood
  infer_instance

def CorePairGood (B : CoreBounds) (x y : CoreJCert) : Prop :=
  let P := fun (e f : ℚ) => B.a.lo*B.b.lo+e*f+f*x.J+e*y.J
  (-(17/200:ℚ) ≤ P B.e.lo B.f.lo ∧ -(17/200:ℚ) ≤ P B.e.hi B.f.lo ∧
  -(17/200:ℚ) ≤ P B.e.lo B.f.hi ∧ -(17/200:ℚ) ≤ P B.e.hi B.f.hi)

instance (B : CoreBounds) (x y : CoreJCert) : Decidable (CorePairGood B x y) := by
  unfold CorePairGood
  dsimp only
  infer_instance

def verifyCore (B : CoreBounds) : CoreTree → Bool
  | .leaf x y => decide (CoreJGood B.a B.e x ∧ CoreJGood B.b B.f y ∧ CorePairGood B x y)
  | .split k m lo hi => verifyCore (cutCore B k m true) lo && verifyCore (cutCore B k m false) hi

theorem core_good_J {a e u v : ℝ} {A E : CoreSegment} {c : CoreJCert}
    (h : XCoreScalar a e u v) (ha : A.holds a) (he : E.holds e) (hg : CoreJGood A E c) :
    (c.J:ℝ) ≤ v-u := by
  obtain ⟨ha0,hE0,hU0,hL0,hU,hL,hj⟩ := hg
  apply xcore_J_box (a0:=(A.lo:ℝ)) (a1:=(A.hi:ℝ)) (e0:=(E.lo:ℝ)) (e1:=(E.hi:ℝ))
    (U:=(c.U:ℝ)) (L:=(c.L:ℝ)) h ha.1 ha.2 he.1 he.2
  · exact_mod_cast ha0
  · exact_mod_cast hE0
  · exact_mod_cast hU0
  · exact_mod_cast hL0
  · rcases hU with hU|hU
    · left
      have hc := (Rat.cast_le (K := ℝ)).mpr hU
      push_cast at hc
      exact hc
    · right; exact_mod_cast hU
  · rcases hL with hL|hL
    · left; exact_mod_cast hL
    · right; exact_mod_cast hL
  · rcases hj with hj|hj
    · left; exact_mod_cast hj
    · right; exact_mod_cast hj

theorem core_leaf_sound {a b e f u v r s : ℝ} {B : CoreBounds} {x y : CoreJCert}
    (hX : XCoreScalar a e u v) (hY : XCoreScalar b f r s)
    (hB : B.holds a e b f) (hx : CoreJGood B.a B.e x) (hy : CoreJGood B.b B.f y)
    (hP : CorePairGood B x y) :
    -(17/200:ℝ) ≤ a*b+e*f+f*(v-u)+e*(s-r) := by
  obtain ⟨ha,he,hb,hf⟩ := hB
  obtain ⟨h00,h10,h01,h11⟩ := hP
  have h1 := core_good_J hX ha he hx
  have h2 := core_good_J hY hb hf hy
  apply core_affine_pair_box (a0:=(B.a.lo:ℝ)) (b0:=(B.b.lo:ℝ)) (e0:=(B.e.lo:ℝ))
    (e1:=(B.e.hi:ℝ)) (f0:=(B.f.lo:ℝ)) (f1:=(B.f.hi:ℝ))
    ?_ ?_ hX.2.1 hY.2.1 ha.1 hb.1 he.1 he.2 hf.1 hf.2 h1 h2
  · have hc := (Rat.cast_le (K := ℝ)).mpr h00
    push_cast at hc
    exact hc
  · have hc := (Rat.cast_le (K := ℝ)).mpr h10
    push_cast at hc
    exact hc
  · have hc := (Rat.cast_le (K := ℝ)).mpr h01
    push_cast at hc
    exact hc
  · have hc := (Rat.cast_le (K := ℝ)).mpr h11
    push_cast at hc
    exact hc
  · have h : 0 ≤ B.a.lo := hx.1
    exact_mod_cast h
  · have h : 0 ≤ B.b.lo := hy.1
    exact_mod_cast h

theorem verifyCore_sound {a b e f u v r s : ℝ}
    (hX : XCoreScalar a e u v) (hY : XCoreScalar b f r s)
    (B : CoreBounds) (T : CoreTree) (hB : B.holds a e b f) (hT : verifyCore B T = true) :
    -(17/200:ℝ) ≤ a*b+e*f+f*(v-u)+e*(s-r) := by
  induction T generalizing B with
  | leaf x y =>
    change decide (CoreJGood B.a B.e x ∧ CoreJGood B.b B.f y ∧ CorePairGood B x y)=true at hT
    obtain ⟨hx,hy,hp⟩ := of_decide_eq_true hT
    exact core_leaf_sound hX hY hB hx hy hp
  | split k m l r ihl ihr =>
    change (verifyCore (cutCore B k m true) l && verifyCore (cutCore B k m false) r)=true at hT
    obtain ⟨hl,hr⟩ := (by simpa only [Bool.and_eq_true_iff] using hT : _ ∧ _)
    obtain ⟨ha,he,hb,hf⟩ := hB
    cases k with
    | a =>
      by_cases hh : a ≤ (m:ℝ)
      · exact ihl (cutCore B .a m true) ⟨⟨ha.1,hh⟩,he,hb,hf⟩ hl
      · exact ihr (cutCore B .a m false) ⟨⟨le_of_lt (lt_of_not_ge hh),ha.2⟩,he,hb,hf⟩ hr
    | e =>
      by_cases hh : e ≤ (m:ℝ)
      · exact ihl (cutCore B .e m true) ⟨ha,⟨he.1,hh⟩,hb,hf⟩ hl
      · exact ihr (cutCore B .e m false) ⟨ha,⟨le_of_lt (lt_of_not_ge hh),he.2⟩,hb,hf⟩ hr
    | b =>
      by_cases hh : b ≤ (m:ℝ)
      · exact ihl (cutCore B .b m true) ⟨ha,he,⟨hb.1,hh⟩,hf⟩ hl
      · exact ihr (cutCore B .b m false) ⟨ha,he,⟨le_of_lt (lt_of_not_ge hh),hb.2⟩,hf⟩ hr
    | f =>
      by_cases hh : f ≤ (m:ℝ)
      · exact ihl (cutCore B .f m true) ⟨ha,he,hb,⟨hf.1,hh⟩⟩ hl
      · exact ihr (cutCore B .f m false) ⟨ha,he,hb,⟨le_of_lt (lt_of_not_ge hh),hf.2⟩⟩ hr

#print axioms verifyCore_sound
end OSP.Borsuk
