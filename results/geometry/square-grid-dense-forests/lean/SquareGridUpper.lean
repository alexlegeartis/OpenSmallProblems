import Init

/-! Exact quadratic-field arithmetic for the upper bound on visibility
of the 0°, 60°, 120° square-grid union. -/
namespace OSP.SquareGridUpper

structure Quad where
  a : Int
  b : Int
  deriving DecidableEq

def qadd (x y : Quad) : Quad := ⟨x.a+y.a,x.b+y.b⟩
def qneg (x : Quad) : Quad := ⟨-x.a,-x.b⟩
def qmul (x y : Quad) : Quad := ⟨x.a*y.a+3*x.b*y.b,x.a*y.b+x.b*y.a⟩
def qscale (n : Int) (x : Quad) : Quad := ⟨n*x.a,n*x.b⟩
def conj (x : Quad) : Quad := ⟨x.a,-x.b⟩
def norm (x : Quad) : Int := x.a*x.a-3*x.b*x.b

private theorem qext {x y : Quad} (ha : x.a=y.a) (hb : x.b=y.b) : x=y := by
  cases x; cases y; simp_all

theorem norm_integral (x : Quad) : qmul x (conj x) = ⟨norm x,0⟩ := by
  apply qext <;> simp [qmul,conj,norm] <;> grind

structure Plane where
  x : Int
  y : Int

def sqlen (p : Plane) : Int := p.x*p.x+p.y*p.y
def dot (p q : Plane) : Int := p.x*q.x+p.y*q.y
def det (p q : Plane) : Int := p.x*q.y-p.y*q.x

/-- Twice the determinant, or twice the dot product, after rotating the
second argument by sixty degrees. The sign encodes the final -R edge. -/
def rotDet (u v : Plane) : Quad := ⟨det u v,dot u v⟩
def rotDot (u v : Plane) : Quad := ⟨dot u v,-det u v⟩

def cyclicSum (n0 n1 n2 : Int) (q0 q1 q2 : Quad) : Quad :=
  qadd (qadd (qscale n2 q0) (qscale n0 q1)) (qscale n1 q2)

def rawSquareSum (u v w : Plane) : Quad :=
  cyclicSum (sqlen u) (sqlen v) (sqlen w) (qmul (rotDet u v) (rotDet u v))
    (qmul (rotDet v w) (rotDet v w)) (qmul (qneg (rotDet w u)) (qneg (rotDet w u)))

def rawProduct (u v w : Plane) : Quad :=
  qmul (qmul (rotDet u v) (rotDet v w)) (qneg (rotDet w u))

def witness (u v w : Plane) : Int :=
  sqlen w * norm (rotDet u v) + sqlen u * norm (rotDet v w) + sqlen v * norm (rotDet w u)

/-- Algebraic form of the cyclic doubled-angle identity; no trig input. -/
theorem cyclic_det_dot_cancel (u v w : Plane) :
    cyclicSum (sqlen u) (sqlen v) (sqlen w)
      (qmul (rotDet u v) (rotDot u v)) (qmul (rotDet v w) (rotDot v w))
      (qmul (qneg (rotDet w u)) (qneg (rotDot w u))) = qneg (rawProduct u v w) := by
  apply qext <;> simp [cyclicSum,rawProduct,rotDet,rotDot,sqlen,dot,det,qadd,qscale,qmul,qneg] <;> grind

private theorem conjugate_rewrite (u v : Plane) :
    qscale 2 (conj (rotDet u v)) = qneg (qadd (rotDet u v) (qmul ⟨0,1⟩ (rotDot u v))) := by
  apply qext <;> simp [qscale,conj,rotDet,rotDot,qneg,qadd,qmul] <;> grind

/-- The integer witness has exact weighted-square/cubic cancellation. For
unscaled normals d_i, this is the identity of the three-grid upper bound. -/
theorem witness_cancellation (u v w : Plane) :
    (⟨2*witness u v w,0⟩ : Quad) =
      qadd (qneg (rawSquareSum u v w)) (qmul ⟨0,1⟩ (rawProduct u v w)) := by
  have h := cyclic_det_dot_cancel u v w
  have ha := congrArg Quad.a h
  have hb := congrArg Quad.b h
  apply qext <;>
    simp [cyclicSum,rawSquareSum,rawProduct,witness,norm,rotDet,rotDot,sqlen,dot,det,qadd,qscale,qmul,qneg] at * <;>
    grind

private theorem int_square_identity (u v : Plane) :
    det u v * det u v + dot u v * dot u v = sqlen u * sqlen v := by
  simp [det,dot,sqlen]
  grind

private theorem nat_square_mod3 {a : Nat} (h : (a*a)%3 = 0) : a%3 = 0 := by
  rw [Nat.mul_mod a a] at h
  have hl := Nat.mod_lt a (by decide : 0 < 3)
  have hcases : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases hcases with h0|h1|h2
  · exact h0
  · simp [h1] at h
  · simp [h2] at h

private theorem no_sqrt3_square (a : Nat) : ∀ b, a*a = 3*(b*b) → a=0 ∧ b=0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b he
    by_cases ha : a=0
    · subst a
      have hbb : b*b=0 := by omega
      exact ⟨rfl, by
        by_cases hb : b=0
        · exact hb
        have hbp : 0 < b := by omega
        have hp := Nat.mul_pos hbp hbp
        omega⟩
    have hmod := congrArg (fun x : Nat => x%3) he
    have haz : a%3=0 := nat_square_mod3 (by simpa using hmod)
    let aa := a/3
    have hae : a=3*aa := by dsimp [aa]; omega
    have hb3 : b*b=3*(aa*aa) := by rw [hae] at he; grind
    have hbmod := congrArg (fun x : Nat => x%3) hb3
    have hbz : b%3=0 := nat_square_mod3 (by simpa using hbmod)
    let bb := b/3
    have hbe : b=3*bb := by dsimp [bb]; omega
    have hh : aa*aa=3*(bb*bb) := by rw [hbe] at hb3; grind
    have hlt : aa<a := by dsimp [aa]; omega
    obtain ⟨hz,_⟩ := ih aa hlt bb hh
    omega

/-- For a nonzero pair of integer normals, the quadratic norm is nonzero. -/
theorem individual_norm_nonzero (u v : Plane) (hu : sqlen u ≠ 0) (hv : sqlen v ≠ 0) :
    norm (rotDet u v) ≠ 0 := by
  intro he
  have hsq : det u v * det u v = 3*(dot u v * dot u v) := by
    simp [norm,rotDet] at he
    grind
  have hnat := congrArg Int.natAbs hsq
  simp [Int.natAbs_mul] at hnat
  obtain ⟨hd,hp⟩ := no_sqrt3_square _ _ hnat
  have hd' : det u v=0 := by omega
  have hp' : dot u v=0 := by omega
  have h := int_square_identity u v
  rw [hd',hp'] at h
  have hz : sqlen u * sqlen v = 0 := by omega
  exact (Int.mul_eq_zero.mp hz).elim hu hv

#print axioms norm_integral
#print axioms cyclic_det_dot_cancel
#print axioms conjugate_rewrite
#print axioms witness_cancellation
#print axioms individual_norm_nonzero
section Ordered
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

noncomputable def mag (x : R) : R := by
  classical
  exact if x < 0 then -x else x

private theorem mag_nonneg (x : R) : 0 ≤ mag x := by
  unfold mag
  split <;> grind only

private theorem mag_of_nonneg {x : R} (hx : 0 ≤ x) : mag x = x := by
  unfold mag
  split <;> grind only

private theorem mag_neg (x : R) : mag (-x) = mag x := by
  unfold mag
  split <;> split <;> grind only

private theorem mag_bound {x b : R} (hl : -b ≤ x) (hu : x ≤ b) : mag x ≤ b := by
  unfold mag
  split <;> grind only

private theorem mag_ge (x : R) : x ≤ mag x ∧ -x ≤ mag x := by
  unfold mag
  split <;> grind only

private theorem mul_mono {a b c d : R} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by
  have h0 : 0 ≤ b := by grind only
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hab hc
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hcd h0
  grind only

private theorem square_nonneg (x : R) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  have hn : 0 ≤ -x := by grind only
  have h := OrderedRing.mul_nonneg hn hn
  grind only

private theorem mag_mul (x y : R) : mag (x*y) = mag x * mag y := by
  classical
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [mag_of_nonneg hx, mag_of_nonneg hy, mag_of_nonneg (OrderedRing.mul_nonneg hx hy)]
  · have hy' : 0 ≤ -y := by grind only
    have he : x * -y = -(x*y) := by grind only
    have h := mag_of_nonneg (OrderedRing.mul_nonneg hx hy')
    rw [he,mag_neg] at h
    rw [mag_of_nonneg hx,← mag_neg y,mag_of_nonneg hy']
    rwa [he]
  · have hx' : 0 ≤ -x := by grind only
    have he : -x * y = -(x*y) := by grind only
    have h := mag_of_nonneg (OrderedRing.mul_nonneg hx' hy)
    rw [he,mag_neg] at h
    rw [← mag_neg x,mag_of_nonneg hx',mag_of_nonneg hy]
    rwa [he]
  · have hx' : 0 ≤ -x := by grind only
    have hy' : 0 ≤ -y := by grind only
    have he : -x * -y = x*y := by grind only
    have h := mag_of_nonneg (OrderedRing.mul_nonneg hx' hy')
    rw [he] at h
    rw [← mag_neg x,← mag_neg y,mag_of_nonneg hx',mag_of_nonneg hy']
    rwa [he]

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem mag_square (x : R) : mag x * mag x = x*x := by
  unfold mag
  split <;> grind only

/-- Quartic upper bound, under the elementary geometric inequalities from
(1) and (2) and the exact embedded witness identity. d_i are twice the
adjacent oriented determinants, and r_i are the actual normal lengths. -/
theorem length_square_bound
    (L Q r0 r1 r2 d0 d1 d2 s A : R)
    (hL : 0 ≤ L) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hQ0 : r0 ≤ Q) (hQ1 : r1 ≤ Q) (hQ2 : r2 ≤ Q)
    (hproj0 : L*mag d0 ≤ 4*(r0+r1)) (hproj1 : L*mag d1 ≤ 4*(r1+r2))
    (hproj2 : L*mag d2 ≤ 4*(r2+r0)) (hang : mag d2 ≤ r2*r0)
    (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hA : 2*A = -(r2*r2*d0*d0+r0*r0*d1*d1+r1*r1*d2*d2)+s*(d0*d1*d2))
    (hnonzero : 0 < r2*r2*d0*d0+r0*r0*d1*d1+r1*r1*d2*d2)
    (hint : A < 0 → 1 ≤ -A) :
    L*L < 192*(Q*Q*Q*Q) := by
  let x0 := r2 * mag d0
  let x1 := r0 * mag d1
  let x2 := r1 * mag d2
  let S := x0*x0+x1*x1+x2*x2
  have ss : S = r2*r2*d0*d0+r0*r0*d1*d1+r1*r1*d2*d2 := by
    dsimp [S,x0,x1,x2]
    have h0 := mag_square d0; have h1 := mag_square d1; have h2 := mag_square d2
    grind
  have sp : 0 < S := by rwa [ss]
  let p := mag (d0*d1*d2)
  have rp : p ≤ x0*x1 := by
    dsimp [p,x0,x1]
    rw [mag_mul,mag_mul]
    have hp := OrderedRing.mul_nonneg (mag_nonneg d0) (mag_nonneg d1)
    have hh := OrderedRing.mul_le_mul_of_nonneg_left hang hp
    grind only
  have pNN : 0 ≤ p := mag_nonneg _
  have rp2 : 2*p ≤ S := by
    have hs := square_nonneg (x0-x1)
    have h2 := square_nonneg x2
    dsimp [S]
    grind only
  have hstrictUpper : s*p < S := by
    by_cases h : 0 < p
    · have hh := OrderedRing.mul_lt_mul_of_pos_right hs2 h
      grind only
    · have he : p = 0 := by grind only
      rw [he]
      grind only
  have hp01 := mag_ge (d0*d1*d2)
  have hpA := OrderedRing.mul_le_mul_of_nonneg_left hp01.1 hs0
  have hnA := OrderedRing.mul_le_mul_of_nonneg_left hp01.2 hs0
  have Aneg : A < 0 := by rw [← ss] at hA; change s*(d0*d1*d2) ≤ s*p at hpA; grind only
  have AnegBound : -A < S := by rw [← ss] at hA; change s*(-(d0*d1*d2)) ≤ s*p at hnA; grind only
  have oneLess : 1 < S := by have hi := hint Aneg; grind only
  have Qnn : 0 ≤ Q := by grind only
  have Qsq := OrderedRing.mul_nonneg Qnn Qnn
  have bound (a b c d : R) (ha : a ≤ Q) (hb : b ≤ Q) (hc : 0 ≤ c) (hcQ : c ≤ Q)
      (hd : L*mag d ≤ 4*(a+b)) : (L*(c*mag d))*(L*(c*mag d)) ≤ 64*(Q*Q*Q*Q) := by
    have h2 : L*mag d ≤ 8*Q := by grind only
    have hmult := OrderedRing.mul_le_mul_of_nonneg_right h2 hc
    have hprod2 : (8: R)*Q*c ≤ (8:R)*Q*Q := by
      have hsc : 0 ≤ (8:R)*Q := by grind only
      exact OrderedRing.mul_le_mul_of_nonneg_left hcQ hsc
    have h0 : L*(c*mag d) ≤ 8*Q*Q := by grind only
    have hnn := OrderedRing.mul_nonneg hL (OrderedRing.mul_nonneg hc (mag_nonneg d))
    have hq := mul_mono hnn hnn h0 h0
    grind only
  have b0 := bound r0 r1 r2 d0 hQ0 hQ1 hr2 hQ2 hproj0
  have b1 := bound r1 r2 r0 d1 hQ1 hQ2 hr0 hQ0 hproj1
  have b2 := bound r2 r0 r1 d2 hQ2 hQ0 hr1 hQ1 hproj2
  change (L*x0)*(L*x0) ≤ _ at b0
  change (L*x1)*(L*x1) ≤ _ at b1
  change (L*x2)*(L*x2) ≤ _ at b2
  have LL := OrderedRing.mul_nonneg hL hL
  by_cases hzero : 0 < L*L
  · have hs := OrderedRing.mul_lt_mul_of_pos_left oneLess hzero
    dsimp [S] at hs
    grind only
  · have hS0 : 0 ≤ 192*(Q*Q*Q*Q) := by
      have h4 := OrderedRing.mul_nonneg Qsq Qsq
      have hh := OrderedRing.mul_nonneg (by grind only : 0 ≤ (192:R)) h4
      grind only
    have hS1 : 0 < 192*(Q*Q*Q*Q) := by
      have hQ : 0 < Q := by
        by_cases hQ' : 0 < Q
        · exact hQ'
        have he : Q=0 := by grind only
        have r0z : r0=0 := by grind only
        have r1z : r1=0 := by grind only
        have r2z : r2=0 := by grind only
        grind only
      have hQ2 := OrderedRing.mul_pos hQ hQ
      have hQ4 := OrderedRing.mul_pos hQ2 hQ2
      have hi := OrderedRing.mul_pos (by grind only : 0 < (192:R)) hQ4
      grind only
    grind only

#print axioms length_square_bound
local instance : IntCast R := Ring.intCast
local instance : NatCast R := Semiring.natCast

section Embedding
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def embed (s : R) (x : Quad) : R := (x.a : R)+s*(x.b : R)

private theorem embed_add (s : R) (x y : Quad) : embed s (qadd x y)=embed s x+embed s y := by
  simp [embed,qadd,Ring.intCast_add]
  grind

private theorem embed_neg (s : R) (x : Quad) : embed s (qneg x) = -embed s x := by
  simp [embed,qneg,Ring.intCast_neg]
  grind

private theorem embed_scale (s : R) (n : Int) (x : Quad) : embed s (qscale n x)=(n : R)*embed s x := by
  simp [embed,qscale,Ring.intCast_mul]
  grind

private theorem embed_mul (s : R) (hs : s*s=3) (x y : Quad) :
    embed s (qmul x y)=embed s x*embed s y := by
  simp [embed,qmul,Ring.intCast_add,Ring.intCast_mul]
  grind

private theorem embed_int (s : R) (a : Int) : embed s ⟨a,0⟩ = (a : R) := by
  simp [embed,Ring.intCast_zero]
  grind

private theorem embed_sqrt (s : R) : embed s ⟨0,1⟩ = s := by
  simp [embed,Ring.intCast_zero,Ring.intCast_one]
  grind

/-- The abstract ordered-ring image of the exact integer witness. The three
determinants are computed, including the sign on the winding edge. -/
theorem embedded_cancellation (u v w : Plane) (s : R) (hs : s*s=3) :
    let d0 := embed s (rotDet u v)
    let d1 := embed s (rotDet v w)
    let d2 := embed s (qneg (rotDet w u))
    2*(witness u v w : R) = -((sqlen w : R)*d0*d0+(sqlen u : R)*d1*d1+(sqlen v : R)*d2*d2)
      + s*(d0*d1*d2) := by
  dsimp
  have h := congrArg (embed s) (witness_cancellation u v w)
  simp [rawSquareSum,cyclicSum,rawProduct,embed_int,embed_neg,embed_add,embed_scale,
    embed_mul s hs,embed_sqrt,Ring.intCast_mul] at h
  rw [embed_neg]
  grind

#print axioms embedded_cancellation
end Embedding

private theorem sq_pos (x : R) (hne : x ≠ 0) : 0 < x*x := by
  by_cases hp : 0 < x
  · exact OrderedRing.mul_pos hp hp
  have hn : 0 < -x := by grind only
  have h := OrderedRing.mul_pos hn hn
  grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem embedding_nonzero (s : R) (hs : s*s=3) (z : Quad)
    (hn : norm z ≠ 0) (hz : ∀ k : Int, (k : R)=0 → k=0) : embed s z ≠ 0 := by
  intro he
  have hh := congrArg (embed s) (norm_integral z)
  rw [embed_mul s hs,embed_int,he] at hh
  apply hn (hz _ _)
  grind only

private theorem eps_finish (L Q eps : R) (he : 0 < eps) (hq : eps*Q=3)
    (hlen : L*L < 192*(Q*Q*Q*Q)) : L*eps*eps < 125 := by
  have ep2 := OrderedRing.mul_pos he he
  have ep4 := OrderedRing.mul_pos ep2 ep2
  have hbound := OrderedRing.mul_lt_mul_of_pos_right hlen ep4
  have hs : (L*eps*eps)*(L*eps*eps) < (15552 : R) := by
    have eq : 192*(Q*Q*Q*Q)*(eps*eps*(eps*eps)) = (15552 : R) := by grind only
    rw [eq] at hbound
    grind only
  by_cases hk : L*eps*eps < 125
  · exact hk
  exfalso
  have hl : 0 ≤ L*eps*eps := by grind only
  have hd : (125:R)*(125:R) ≤ (L*eps*eps)*(L*eps*eps) := by
    apply mul_mono <;> grind only
  grind only

/-- Purely ordered-arithmetic conclusion after the short-normal inputs.
The three geometric determinant estimates are L times the magnitudes of the
*twice* determinants. The length and base-vector labels are not rounded. -/
theorem three_grid_upper_from_short_normals (u v w : Plane) (s L Q eps r0 r1 r2 : R)
    (hs : s*s=3) (hs0 : 0 ≤ s) (hL : 8 ≤ L)
    (he : 0 < eps) (hQ : eps*Q=3)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (hQ0 : r0 ≤ Q) (hQ1 : r1 ≤ Q) (hQ2 : r2 ≤ Q)
    (hN0 : (sqlen u : R)=r0*r0) (hN1 : (sqlen v : R)=r1*r1) (hN2 : (sqlen w : R)=r2*r2)
    (hproj0 : L*mag (embed s (rotDet u v)) ≤ 4*(r0+r1))
    (hproj1 : L*mag (embed s (rotDet v w)) ≤ 4*(r1+r2))
    (hproj2 : L*mag (embed s (qneg (rotDet w u))) ≤ 4*(r2+r0))
    (int_zero : ∀ k : Int, (k : R)=0 → k=0)
    (int_gap : ∀ k : Int, (k : R)<0 → 1 ≤ -(k : R)) : L*eps*eps < 125 := by
  let d0 := embed s (rotDet u v)
  let d1 := embed s (rotDet v w)
  let d2 := embed s (qneg (rotDet w u))
  have h0 : 0 < r0 := by grind only
  have h1 : 0 < r1 := by grind only
  have h2 : 0 < r2 := by grind only
  have r0sq := OrderedRing.mul_pos h0 h0
  have r1sq := OrderedRing.mul_pos h1 h1
  have r2sq := OrderedRing.mul_pos h2 h2
  have hu : sqlen u ≠ 0 := by intro h; rw [h,Ring.intCast_zero] at hN0; grind only
  have hv : sqlen v ≠ 0 := by intro h; rw [h,Ring.intCast_zero] at hN1; grind only
  have dn := embedding_nonzero s hs _ (individual_norm_nonzero u v hu hv) int_zero
  have hdp : 0 < d0*d0 := sq_pos d0 dn
  have hsp := OrderedRing.mul_pos r2sq hdp
  have hs1 := OrderedRing.mul_nonneg (square_nonneg r0) (square_nonneg d1)
  have hs2 := OrderedRing.mul_nonneg (square_nonneg r1) (square_nonneg d2)
  have hnz : 0 < r2*r2*d0*d0+r0*r0*d1*d1+r1*r1*d2*d2 := by grind only
  have sSmall : s < 2 := by
    by_cases h : s < 2
    · exact h
    have hh : (2:R)*(2:R) ≤ s*s := by apply mul_mono <;> grind only
    grind only
  have hangle : mag d2 ≤ r2*r0 := by
    have hxy := OrderedRing.mul_le_mul_of_nonneg_right hr2 (by grind only : 0 ≤ r0)
    have hyx := OrderedRing.mul_le_mul_of_nonneg_left hr0 (by grind only : 0 ≤ r2)
    have hlen := OrderedRing.mul_le_mul_of_nonneg_right hL (mag_nonneg d2)
    change L*mag d2 ≤ _ at hproj2
    grind only
  have hc : 2*(witness u v w : R) =
       -(r2*r2*d0*d0+r0*r0*d1*d1+r1*r1*d2*d2)+s*(d0*d1*d2) := by
    have ha := embedded_cancellation u v w s hs
    dsimp at ha
    rwa [hN0,hN1,hN2] at ha
  have hl := length_square_bound L Q r0 r1 r2 d0 d1 d2 s (witness u v w : R)
    (by grind only) (by grind only) (by grind only) (by grind only)
    hQ0 hQ1 hQ2 hproj0 hproj1 hproj2 hangle hs0 sSmall hc hnz (int_gap _)
  exact eps_finish L Q eps he hQ hl

#print axioms three_grid_upper_from_short_normals

section Rotations
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def planarDet (x y : R × R) : R := x.1*y.2-x.2*y.1
def baseVec (u : Plane) : R × R := ((u.x : R),(u.y : R))
/-- Represent the rotated vectors multiplied by two, avoiding division. -/
def twiceSixty (s : R) (u : Plane) : R × R :=
  ((u.x : R)-s*(u.y : R),(u.y : R)+s*(u.x : R))
def twiceHundredTwenty (s : R) (u : Plane) : R × R :=
  (-(u.x : R)-s*(u.y : R),-(u.y : R)+s*(u.x : R))

theorem rotated_det_identification (u v w : Plane) (s : R) (hs : s*s=3) :
    planarDet (baseVec u) (twiceSixty s v)=embed s (rotDet u v) ∧
    planarDet (twiceSixty s v) (twiceHundredTwenty s w)=2*embed s (rotDet v w) ∧
    planarDet (twiceHundredTwenty s w) (baseVec u)=embed s (qneg (rotDet w u)) := by
  simp [planarDet,baseVec,twiceSixty,twiceHundredTwenty,embed,rotDet,qneg,dot,det,
    Ring.intCast_add,Ring.intCast_mul,Ring.intCast_sub,Ring.intCast_neg]
  grind

#print axioms rotated_det_identification
end Rotations

/-- For the complementary short-segment case the numerical bound is immediate. -/
theorem three_grid_short_segment (L eps : R) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (h : L*eps < 8) : L*eps*eps < 125 := by
  have hh := OrderedRing.mul_le_mul_of_nonneg_right (by grind only : L*eps ≤ 8) he0
  grind only

#print axioms three_grid_short_segment

end Ordered

end OSP.SquareGridUpper
