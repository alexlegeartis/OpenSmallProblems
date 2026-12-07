import Init

/-! Exact rational-coordinate verification of the m = 5 example in
OpenSmallProblems, smooth-fourfold-nonintegral-adjoint. -/
namespace OSP.SmoothFourfoldAdjoint

set_option maxHeartbeats 39000

structure Q4 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq

def mid (x y : Q4) : Q4 :=
  ⟨(x.a+y.a)/2, (x.b+y.b)/2, (x.c+y.c)/2, (x.d+y.d)/2⟩

def Extreme (S : Q4 → Prop) (p : Q4) : Prop :=
  S p ∧ ∀ x y, S x → S y → mid x y = p → x = p ∧ y = p

private theorem qext {x y : Q4} (ha : x.a=y.a) (hb : x.b=y.b)
    (hc : x.c=y.c) (hd : x.d=y.d) : x=y := by
  cases x; cases y; simp_all

def P (z : Q4) : Prop :=
  1 ≤ z.a ∧ 0 ≤ z.b ∧ 0 ≤ z.c ∧ 0 ≤ 2*z.d-z.a-z.b-z.c ∧ 1 ≤ z.d ∧ z.d ≤ 5

def adjoint (z : Q4) : Prop :=
  2 ≤ z.a ∧ 1 ≤ z.b ∧ 1 ≤ z.c ∧ 1 ≤ 2*z.d-z.a-z.b-z.c ∧ 2 ≤ z.d ∧ z.d ≤ 4

def S (z : Q4) : Prop :=
  0 ≤ z.a ∧ 0 ≤ z.b ∧ 0 ≤ z.c ∧ 0 ≤ z.d ∧
  1 ≤ z.a+z.b+z.c+z.d ∧ z.a+z.b+z.c+z.d ≤ 9

def sum (q : Q4) : Rat := q.a+q.b+q.c+q.d

def encode (x : Q4) : Q4 := ⟨x.a-1, x.b, x.c, 2*x.d-x.a-x.b-x.c⟩
def decode (q : Q4) : Q4 := ⟨q.a+1, q.b, q.c, (sum q+1)/2⟩

theorem inverses (x q : Q4) : decode (encode x) = x ∧ encode (decode q) = q := by
  constructor <;> apply qext <;> simp [encode, decode, sum] <;> grind only

theorem encode_mem (x : Q4) : P x ↔ S (encode x) := by
  simp [P, S, encode]; grind only

theorem decode_mem (q : Q4) : S q ↔ P (decode q) := by
  rw [encode_mem, (inverses (decode q) q).2]

theorem decode_mid (x y : Q4) : decode (mid x y) = mid (decode x) (decode y) := by
  apply qext <;> simp [mid, decode, sum] <;> grind only

theorem affine_preserves_extremality (q : Q4) : Extreme S q ↔ Extreme P (decode q) := by
  constructor
  · rintro ⟨hq, he⟩
    refine ⟨(decode_mem q).mp hq, ?_⟩
    intro x y hx hy hmid
    have ex := (inverses x (encode x)).1
    have ey := (inverses y (encode y)).1
    have hm : decode (mid (encode x) (encode y)) = decode q := by
      rw [decode_mid, ex, ey, hmid]
    have hm' := congrArg encode hm
    rw [(inverses x (mid (encode x) (encode y))).2, (inverses x q).2] at hm'
    obtain ⟨hx', hy'⟩ := he _ _ ((encode_mem x).mp hx) ((encode_mem y).mp hy) hm'
    exact ⟨by rw [← ex, hx'], by rw [← ey, hy']⟩
  · rintro ⟨hq, he⟩
    refine ⟨(decode_mem q).mpr hq, ?_⟩
    intro x y hx hy hmid
    obtain ⟨hx', hy'⟩ := he _ _ ((decode_mem x).mp hx) ((decode_mem y).mp hy)
      (by rw [← decode_mid, hmid])
    have fx := congrArg encode hx'
    have fy := congrArg encode hy'
    rw [(inverses (decode x) x).2, (inverses (decode q) q).2] at fx
    rw [(inverses (decode y) y).2, (inverses (decode q) q).2] at fy
    exact ⟨fx, fy⟩

private theorem sum_bounds {q : Q4} (hq : S q) :
    0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c ∧ 0 ≤ q.d ∧ 1 ≤ sum q ∧ sum q ≤ 9 := hq

private theorem not_midpoint (q x y : Q4) (hx : S x) (hy : S y)
    (hm : mid x y = q) (hne : x ≠ q) : ¬ Extreme S q := by
  intro h; exact hne (h.2 x y hx hy hm).1

private theorem axis_point (q : Q4) (hq : Extreme S q) :
    q = ⟨sum q,0,0,0⟩ ∨ q = ⟨0,sum q,0,0⟩ ∨
    q = ⟨0,0,sum q,0⟩ ∨ q = ⟨0,0,0,sum q⟩ := by
  obtain ⟨ha,hb,hc,hd,hl,hu⟩ := sum_bounds hq.1
  have block_ab : ¬ (0 < q.a ∧ 0 < q.b) := by
    rintro ⟨hi,hj⟩
    let ε : Rat := if q.a ≤ q.b then q.a else q.b
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hi' : ε ≤ q.a := by dsimp [ε]; split <;> grind only
    have hj' : ε ≤ q.b := by dsimp [ε]; split <;> grind only
    let x : Q4 := ⟨q.a + ε, q.b - ε, q.c, q.d⟩
    let y : Q4 := ⟨q.a - ε, q.b + ε, q.c, q.d⟩
    apply not_midpoint q x y (by simp [S,x]; unfold sum at hl hu; grind only)
      (by simp [S,y]; unfold sum at hl hu; grind only)
      (by apply qext <;> simp [mid,x,y] <;> grind only)
    · intro h
      have hh := congrArg Q4.a h
      simp [x] at hh
      grind only
    · exact hq
  have block_ac : ¬ (0 < q.a ∧ 0 < q.c) := by
    rintro ⟨hi,hj⟩
    let ε : Rat := if q.a ≤ q.c then q.a else q.c
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hi' : ε ≤ q.a := by dsimp [ε]; split <;> grind only
    have hj' : ε ≤ q.c := by dsimp [ε]; split <;> grind only
    let x : Q4 := ⟨q.a + ε, q.b, q.c - ε, q.d⟩
    let y : Q4 := ⟨q.a - ε, q.b, q.c + ε, q.d⟩
    apply not_midpoint q x y (by simp [S,x]; unfold sum at hl hu; grind only)
      (by simp [S,y]; unfold sum at hl hu; grind only)
      (by apply qext <;> simp [mid,x,y] <;> grind only)
    · intro h
      have hh := congrArg Q4.a h
      simp [x] at hh
      grind only
    · exact hq
  have block_ad : ¬ (0 < q.a ∧ 0 < q.d) := by
    rintro ⟨hi,hj⟩
    let ε : Rat := if q.a ≤ q.d then q.a else q.d
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hi' : ε ≤ q.a := by dsimp [ε]; split <;> grind only
    have hj' : ε ≤ q.d := by dsimp [ε]; split <;> grind only
    let x : Q4 := ⟨q.a + ε, q.b, q.c, q.d - ε⟩
    let y : Q4 := ⟨q.a - ε, q.b, q.c, q.d + ε⟩
    apply not_midpoint q x y (by simp [S,x]; unfold sum at hl hu; grind only)
      (by simp [S,y]; unfold sum at hl hu; grind only)
      (by apply qext <;> simp [mid,x,y] <;> grind only)
    · intro h
      have hh := congrArg Q4.a h
      simp [x] at hh
      grind only
    · exact hq
  have block_bc : ¬ (0 < q.b ∧ 0 < q.c) := by
    rintro ⟨hi,hj⟩
    let ε : Rat := if q.b ≤ q.c then q.b else q.c
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hi' : ε ≤ q.b := by dsimp [ε]; split <;> grind only
    have hj' : ε ≤ q.c := by dsimp [ε]; split <;> grind only
    let x : Q4 := ⟨q.a, q.b + ε, q.c - ε, q.d⟩
    let y : Q4 := ⟨q.a, q.b - ε, q.c + ε, q.d⟩
    apply not_midpoint q x y (by simp [S,x]; unfold sum at hl hu; grind only)
      (by simp [S,y]; unfold sum at hl hu; grind only)
      (by apply qext <;> simp [mid,x,y] <;> grind only)
    · intro h
      have hh := congrArg Q4.b h
      simp [x] at hh
      grind only
    · exact hq
  have block_bd : ¬ (0 < q.b ∧ 0 < q.d) := by
    rintro ⟨hi,hj⟩
    let ε : Rat := if q.b ≤ q.d then q.b else q.d
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hi' : ε ≤ q.b := by dsimp [ε]; split <;> grind only
    have hj' : ε ≤ q.d := by dsimp [ε]; split <;> grind only
    let x : Q4 := ⟨q.a, q.b + ε, q.c, q.d - ε⟩
    let y : Q4 := ⟨q.a, q.b - ε, q.c, q.d + ε⟩
    apply not_midpoint q x y (by simp [S,x]; unfold sum at hl hu; grind only)
      (by simp [S,y]; unfold sum at hl hu; grind only)
      (by apply qext <;> simp [mid,x,y] <;> grind only)
    · intro h
      have hh := congrArg Q4.b h
      simp [x] at hh
      grind only
    · exact hq
  have block_cd : ¬ (0 < q.c ∧ 0 < q.d) := by
    rintro ⟨hi,hj⟩
    let ε : Rat := if q.c ≤ q.d then q.c else q.d
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hi' : ε ≤ q.c := by dsimp [ε]; split <;> grind only
    have hj' : ε ≤ q.d := by dsimp [ε]; split <;> grind only
    let x : Q4 := ⟨q.a, q.b, q.c + ε, q.d - ε⟩
    let y : Q4 := ⟨q.a, q.b, q.c - ε, q.d + ε⟩
    apply not_midpoint q x y (by simp [S,x]; unfold sum at hl hu; grind only)
      (by simp [S,y]; unfold sum at hl hu; grind only)
      (by apply qext <;> simp [mid,x,y] <;> grind only)
    · intro h
      have hh := congrArg Q4.c h
      simp [x] at hh
      grind only
    · exact hq
  by_cases ha' : 0 < q.a
  · left; apply qext <;> simp [sum] <;> grind only
  by_cases hb' : 0 < q.b
  · right; left; apply qext <;> simp [sum] <;> grind only
  by_cases hc' : 0 < q.c
  · right; right; left; apply qext <;> simp [sum] <;> grind only
  right; right; right; apply qext <;> simp [sum] <;> grind only

private theorem extreme_axis_a (s : Rat) : Extreme S ⟨s, 0, 0, 0⟩ ↔ s = 1 ∨ s = 9 := by
  constructor
  · intro he
    have hs := sum_bounds he.1
    have h1 : 1 ≤ s := by
      have h := hs.2.2.2.2.1
      simp [sum] at h
      grind only
    have h9 : s ≤ 9 := by
      have h := hs.2.2.2.2.2
      simp [sum] at h
      grind only
    by_cases l : s = 1
    · exact Or.inl l
    by_cases u : s = 9
    · exact Or.inr u
    let ε : Rat := if s-1 ≤ 9-s then s-1 else 9-s
    have hp : 0 < ε := by dsimp [ε]; split <;> grind only
    have hLow : ε ≤ s-1 := by dsimp [ε]; split <;> grind only
    have hUp : ε ≤ 9-s := by dsimp [ε]; split <;> grind only
    exfalso
    apply not_midpoint ⟨s, 0, 0, 0⟩ ⟨s+ε, 0, 0, 0⟩ ⟨s-ε, 0, 0, 0⟩
      (by simp [S]; grind only) (by simp [S]; grind only)
      (by apply qext <;> simp [mid] <;> grind only) _ he
    intro hm
    have hh := congrArg Q4.a hm
    change s+ε = s at hh
    grind only
  · intro hs
    refine ⟨by rcases hs with h|h <;> subst s <;> unfold S <;> decide +kernel, ?_⟩
    intro x y hx hy hmid
    have ha := congrArg Q4.a hmid
    change (x.a+y.a)/2 = s at ha
    have hb := congrArg Q4.b hmid
    change (x.b+y.b)/2 = 0 at hb
    have hc := congrArg Q4.c hmid
    change (x.c+y.c)/2 = 0 at hc
    have hd := congrArg Q4.d hmid
    change (x.d+y.d)/2 = 0 at hd
    unfold S at hx hy
    constructor <;> apply qext <;> dsimp <;> grind only

private def rot (x : Q4) : Q4 := ⟨x.d,x.a,x.b,x.c⟩
private def invRot (x : Q4) : Q4 := ⟨x.b,x.c,x.d,x.a⟩
private theorem rot_inv (x : Q4) : rot (invRot x) = x := by cases x; rfl
private theorem inv_rot (x : Q4) : invRot (rot x) = x := by cases x; rfl
private theorem rot_mem (x : Q4) : S (rot x) ↔ S x := by simp [S,rot]; grind only
private theorem rot_mid (x y : Q4) : rot (mid x y) = mid (rot x) (rot y) := rfl
private theorem rotate_extreme (q : Q4) : Extreme S (rot q) ↔ Extreme S q := by
  constructor
  · rintro ⟨h,hE⟩
    refine ⟨(rot_mem _).mp h,?_⟩
    intro x y hx hy hm
    obtain ⟨ex,ey⟩ := hE (rot x) (rot y) ((rot_mem _).mpr hx) ((rot_mem _).mpr hy)
      (by rw [← rot_mid, hm])
    exact ⟨by simpa only [inv_rot] using congrArg invRot ex,
      by simpa only [inv_rot] using congrArg invRot ey⟩
  · rintro ⟨h,hE⟩
    refine ⟨(rot_mem _).mpr h,?_⟩
    intro x y hx hy hm
    have hmx : mid (invRot x) (invRot y) = q := by
      have q' : rot (mid (invRot x) (invRot y)) = rot q := by
        rwa [rot_mid,rot_inv,rot_inv]
      simpa only [inv_rot] using congrArg invRot q'
    obtain ⟨ex,ey⟩ := hE _ _ (by rwa [← rot_mem (invRot x), rot_inv])
      (by rwa [← rot_mem (invRot y), rot_inv]) hmx
    exact ⟨by simpa only [rot_inv] using congrArg rot ex,
      by simpa only [rot_inv] using congrArg rot ey⟩

private theorem extreme_axis_b (s : Rat) : Extreme S ⟨0,s,0,0⟩ ↔ s = 1 ∨ s = 9 :=
  (rotate_extreme ⟨s,0,0,0⟩).trans (extreme_axis_a s)
private theorem extreme_axis_c (s : Rat) : Extreme S ⟨0,0,s,0⟩ ↔ s = 1 ∨ s = 9 :=
  (rotate_extreme ⟨0,s,0,0⟩).trans (extreme_axis_b s)
private theorem extreme_axis_d (s : Rat) : Extreme S ⟨0,0,0,s⟩ ↔ s = 1 ∨ s = 9 :=
  (rotate_extreme ⟨0,0,s,0⟩).trans (extreme_axis_c s)

private def axisVertices : List Q4 := [⟨1, 0, 0, 0⟩, ⟨9, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 9, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 9, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 9⟩]
def vertices : List Q4 := [⟨2,0,0,1⟩, ⟨10,0,0,5⟩, ⟨1,1,0,1⟩, ⟨1,9,0,5⟩, ⟨1,0,1,1⟩, ⟨1,0,9,5⟩, ⟨1,0,0,1⟩, ⟨1,0,0,5⟩]

private theorem axis_vertices_exact (q : Q4) : Extreme S q ↔ q ∈ axisVertices := by
  constructor
  · intro he
    rcases axis_point q he with h|h|h|h
    · rw [h] at he ⊢
      rcases (extreme_axis_a _).mp he with hl|hu
      · rw [hl]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inl True.intro
      · rw [hu]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inl True.intro)
    · rw [h] at he ⊢
      rcases (extreme_axis_b _).mp he with hl|hu
      · rw [hl]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inr (Or.inl True.intro))
      · rw [hu]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inl True.intro)))
    · rw [h] at he ⊢
      rcases (extreme_axis_c _).mp he with hl|hu
      · rw [hl]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))
      · rw [hu]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))))
    · rw [h] at he ⊢
      rcases (extreme_axis_d _).mp he with hl|hu
      · rw [hl]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))))
      · rw [hu]
        simp only [axisVertices,List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (True.intro)))))))
  · intro hm
    simp only [axisVertices, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h|h|h|h|h|h|h|h <;> subst q
    · exact (extreme_axis_a 1).mpr (Or.inl rfl)
    · exact (extreme_axis_a 9).mpr (Or.inr rfl)
    · exact (extreme_axis_b 1).mpr (Or.inl rfl)
    · exact (extreme_axis_b 9).mpr (Or.inr rfl)
    · exact (extreme_axis_c 1).mpr (Or.inl rfl)
    · exact (extreme_axis_c 9).mpr (Or.inr rfl)
    · exact (extreme_axis_d 1).mpr (Or.inl rfl)
    · exact (extreme_axis_d 9).mpr (Or.inr rfl)

private theorem listed_images : axisVertices.map decode = vertices := by decide +kernel

theorem vertices_exact (x : Q4) : Extreme P x ↔ x ∈ vertices := by
  have hx := (inverses x (encode x)).1
  constructor
  · intro he
    have hp : Extreme P (decode (encode x)) := by rwa [hx]
    have hs := (axis_vertices_exact _).mp ((affine_preserves_extremality _).mpr hp)
    rw [← listed_images]
    exact List.mem_map.mpr ⟨encode x, hs, hx⟩
  · intro hm
    rw [← listed_images] at hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact (affine_preserves_extremality _).mp ((axis_vertices_exact _).mpr hq)

theorem eight_distinct_vertices : vertices.length = 8 ∧ vertices.Nodup := by decide

def integral (p : Q4) : Prop := p.a.den = 1 ∧ p.b.den = 1 ∧ p.c.den = 1 ∧ p.d.den = 1

theorem all_vertices_integral (p : Q4) (h : Extreme P p) : integral p := by
  have hm := (vertices_exact p).mp h
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst p <;> unfold integral <;> decide +kernel

private def fractional : Q4 := ⟨2,1,1,5/2⟩

private theorem fractional_lowest (p : Q4) (hp : adjoint p) :
    5/2 ≤ p.d ∧ (p.d = 5/2 → p = fractional) := by
  unfold adjoint at hp
  refine ⟨by grind only, ?_⟩
  intro ht
  apply qext <;> simp [fractional] <;> grind only

theorem nonintegral_adjoint : ∃ p, Extreme adjoint p ∧ ¬ integral p := by
  refine ⟨fractional,⟨by unfold adjoint fractional; decide +kernel,?_⟩,by unfold integral fractional; decide +kernel⟩
  intro x y hx hy hm
  have h := congrArg Q4.d hm
  change (x.d+y.d)/2 = 5/2 at h
  obtain ⟨xl,xe⟩ := fractional_lowest x hx
  obtain ⟨yl,ye⟩ := fractional_lowest y hy
  exact ⟨xe (by grind only), ye (by grind only)⟩

#print axioms vertices_exact
#print axioms all_vertices_integral
#print axioms nonintegral_adjoint


inductive Facet where | a | b | c | slope | bottom | top
  deriving DecidableEq

def facets : List Facet := [.a,.b,.c,.slope,.bottom,.top]
structure Z4 where
  a : Int
  b : Int
  c : Int
  d : Int

def normal : Facet → Z4
  | .a => ⟨1,0,0,0⟩
  | .b => ⟨0,1,0,0⟩
  | .c => ⟨0,0,1,0⟩
  | .slope => ⟨-1,-1,-1,2⟩
  | .bottom => ⟨0,0,0,1⟩
  | .top => ⟨0,0,0,-1⟩

def value (i : Facet) (x : Q4) : Rat := match i with
  | .a => x.a | .b => x.b | .c => x.c
  | .slope => 2*x.d-x.a-x.b-x.c
  | .bottom => x.d | .top => -x.d

theorem value_dot (i : Facet) (x : Q4) :
    value i x = ((normal i).a : Rat)*x.a + ((normal i).b : Rat)*x.b +
      ((normal i).c : Rat)*x.c + ((normal i).d : Rat)*x.d := by
  cases i <;> simp [normal,value] <;> grind only

def threshold : Facet → Rat
  | .a | .bottom => 1
  | .top => -5
  | _ => 0

def primitive (n : Z4) : Prop := n.a.natAbs = 1 ∨ n.b.natAbs = 1 ∨ n.c.natAbs = 1 ∨ n.d.natAbs = 1

theorem facets_primitive (i : Facet) : primitive (normal i) := by cases i <;> unfold primitive <;> decide +kernel

theorem original_facets (x : Q4) : P x ↔ ∀ i, threshold i ≤ value i x := by
  constructor
  · intro hp i
    cases i <;> simp [threshold,value] <;> unfold P at hp <;> grind only
  · intro h
    have a := h .a; have b := h .b; have c := h .c
    have s := h .slope; have l := h .bottom; have u := h .top
    simp [threshold,value] at a b c s l u
    unfold P; grind only

theorem shifted_facets (x : Q4) : adjoint x ↔ ∀ i, threshold i+1 ≤ value i x := by
  constructor
  · intro hp i
    cases i <;> simp [threshold,value] <;> unfold adjoint at hp <;> grind only
  · intro h
    have a := h .a; have b := h .b; have c := h .c
    have s := h .slope; have l := h .bottom; have u := h .top
    simp [threshold,value] at a b c s l u
    unfold adjoint; grind only

def facetWitness : Facet → Q4
  | .a => ⟨1,1,1,3⟩
  | .b => ⟨2,0,1,3⟩
  | .c => ⟨2,1,0,3⟩
  | .slope => ⟨2,2,2,3⟩
  | .bottom => ⟨5/4,1/4,1/4,1⟩
  | .top => ⟨2,1,1,5⟩

theorem exact_facet_witness (i j : Facet) :
    value i (facetWitness i) = threshold i ∧
    (i ≠ j → threshold j < value j (facetWitness i)) := by
  cases i <;> cases j <;> decide +kernel

theorem interior_lattice_witness : ∃ x, integral x ∧ ∀ i, threshold i < value i x := by
  refine ⟨⟨2,1,1,3⟩,by unfold integral; decide +kernel,?_⟩
  intro i; cases i <;> decide +kernel

theorem bounded_model (x : Q4) (hx : P x) :
    1 ≤ x.a ∧ x.a ≤ 10 ∧ 0 ≤ x.b ∧ x.b ≤ 9 ∧
    0 ≤ x.c ∧ x.c ≤ 9 ∧ 1 ≤ x.d ∧ x.d ≤ 5 := by
  unfold P at hx
  grind only

theorem interior_box (x : Q4)
    (ha : 15/8 < x.a ∧ x.a < 17/8) (hb : 7/8 < x.b ∧ x.b < 9/8)
    (hc : 7/8 < x.c ∧ x.c < 9/8) (hd : 23/8 < x.d ∧ x.d < 25/8) : P x := by
  unfold P
  grind only

theorem adjoint_strict_witness : ∃ x, ∀ i, threshold i+1 < value i x := by
  refine ⟨⟨9/4,5/4,5/4,7/2⟩,?_⟩
  intro i; cases i <;> decide +kernel

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4 (w x y z : Z4) : Int :=
  w.a*det3 x.b x.c x.d y.b y.c y.d z.b z.c z.d
  - w.b*det3 x.a x.c x.d y.a y.c y.d z.a z.c z.d
  + w.c*det3 x.a x.b x.d y.a y.b y.d z.a z.b z.d
  - w.d*det3 x.a x.b x.c y.a y.b y.c z.a z.b z.c

def activeFacets (x : Q4) : List Facet := facets.filter (fun i => decide (value i x = threshold i))
def unitDetNormals : List Facet → Bool
  | [i,j,k,l] => decide ((det4 (normal i) (normal j) (normal k) (normal l)).natAbs = 1)
  | _ => false

theorem listed_vertices_smooth (p : Q4) (hm : p ∈ vertices) : unitDetNormals (activeFacets p) = true := by
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst p <;> decide +kernel

#print axioms value_dot
#print axioms facets_primitive
#print axioms original_facets
#print axioms shifted_facets
#print axioms exact_facet_witness
#print axioms interior_lattice_witness
#print axioms listed_vertices_smooth
#print axioms bounded_model
#print axioms interior_box
#print axioms adjoint_strict_witness

theorem all_vertices_smooth (p : Q4) (h : Extreme P p) : unitDetNormals (activeFacets p) = true :=
  listed_vertices_smooth p ((vertices_exact p).mp h)

#print axioms all_vertices_smooth
#print axioms eight_distinct_vertices

end OSP.SmoothFourfoldAdjoint
