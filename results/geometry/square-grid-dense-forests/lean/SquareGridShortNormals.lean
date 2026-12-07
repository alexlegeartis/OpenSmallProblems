import Init

namespace OSP.SquareGridShortNormals

/-- Bézout suffices to find the first-period slice nearest to a lattice ordinate. -/
theorem choose_lattice_slice (p q a b k : Int) (hq : 0<q) (hbez : p*a+q*b=1) :
    ∃ j m : Int, 0 ≤ j ∧ j < q ∧ k+j*p=q*m := by
  let t := (-k*a)/q
  let j := (-k*a)%q
  refine ⟨j,k*b-p*t,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hq,?_⟩
  have h := Int.mul_ediv_add_emod (-k*a) q
  change q*t + j = -k*a at h
  have h2 : p*j+p*(q*t)=p*(-k*a) := by grind only
  have h3 : k*(p*a)+k*(q*b)=k := by grind only
  grind only

open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
local instance : IntCast R := Ring.intCast
local instance : NatCast R := Semiring.natCast

/-- Standard floor/ceiling/rounding and integer embedding facts for the real
numbers (spelled out because no Mathlib real type is required here). -/
structure IntegerCoordinates (R : Type) [CommRing R] [LE R] [LT R] : Prop where
  ordered : ∀ a b : Int, a ≤ b → (a : R) ≤ (b : R)
  strict : ∀ a b : Int, a < b → (a : R) < (b : R)
  floor : ∀ x : R, ∃ n : Int, (n : R) ≤ x ∧ x < (n : R)+1
  ceil : ∀ x : R, ∃ k : Int, x ≤ (k : R) ∧ (k : R) < x+1
  nearest : ∀ x : R, ∃ k : Int, -1 ≤ 2*(x-(k : R)) ∧ 2*(x-(k : R)) ≤ 1

/-- Ordinary one-dimensional Dirichlet approximation, reduced to lowest
terms; the last two integers are Bézout coefficients for p and q. -/
def ReducedDirichlet (R : Type) [CommRing R] [LE R] [LT R] : Prop :=
  ∀ (alpha : R) (N : Int), 0 < N → ∃ p q a b : Int,
    1 ≤ q ∧ q ≤ N ∧ p*a+q*b=1 ∧
    -1 ≤ (N : R)*((q : R)*alpha-(p : R)) ∧ (N : R)*((q : R)*alpha-(p : R)) ≤ 1

/-- No point at an integral abscissa on this closed segment lies within the
allowed ordinate distance of an integer. The horizontal travel parameter
is the same segment when its x speed is positive. -/
def Misses (x y alpha travel eps : R) : Prop :=
  ∀ k m : Int, x ≤ (k : R) → (k : R) ≤ x+travel →
    ¬(-eps ≤ y+alpha*((k : R)-x)-(m : R) ∧
      y+alpha*((k : R)-x)-(m : R) ≤ eps)

/-- All N consecutive integer-abscissa slices belong to the closed segment. -/
theorem literal_slices (ic : IntegerCoordinates R) (x travel : R) (k N j : Int)
    (hceil0 : x ≤ (k : R)) (hceil1 : (k : R) < x+1) (hfloor : (N : R) ≤ travel)
    (hj0 : 0 ≤ j) (hjN : j<N) : x ≤ ((k+j : Int) : R) ∧ ((k+j : Int) : R) ≤ x+travel := by
  have hj : j+1 ≤ N := by omega
  have h0 := ic.ordered 0 j hj0
  have h1 := ic.ordered (j+1) N hj
  simp [Ring.intCast_zero] at h0
  simp [Ring.intCast_add,Ring.intCast_one] at h1
  rw [Ring.intCast_add]
  grind only

private theorem multiply_bounds (c x b : R) (hc : 0 ≤ c) (h0 : -b ≤ x) (h1 : x ≤ b) :
    -(c*b) ≤ c*x ∧ c*x ≤ c*b := by
  have hl := OrderedRing.mul_le_mul_of_nonneg_left h0 hc
  have hu := OrderedRing.mul_le_mul_of_nonneg_left h1 hc
  grind only

private theorem cross_cancel (c x b : R) (hp : 0<c) (h0 : -(c*b) ≤ c*x) (h1 : c*x ≤ c*b) :
    -b ≤ x ∧ x ≤ b := by
  constructor
  · by_cases hh : -b ≤ x
    · exact hh
    have hh' : x < -b := by grind only
    have h := OrderedRing.mul_lt_mul_of_pos_left hh' hp
    grind only
  · by_cases hh : x ≤ b
    · exact hh
    have hh' : b < x := by grind only
    have h := OrderedRing.mul_lt_mul_of_pos_left hh' hp
    grind only

/-- Extract a nearby lattice ordinate in a finite progression whenever
q*eps ≥ 1; everything, including the nearest-period index, is exact. -/
theorem denominator_small (ic : IntegerCoordinates R) (N p q a b : Int)
    (alpha beta eps : R) (hq : 1 ≤ q) (hqN : q≤N) (hbez : p*a+q*b=1)
    (herr0 : -1 ≤ (N : R)*((q : R)*alpha-(p : R)))
    (herr1 : (N : R)*((q : R)*alpha-(p : R)) ≤ 1)
    (heps : 2 ≤ (N : R)*eps)
    (miss : ∀ j m : Int, 0≤j → j<N →
      ¬(-eps ≤ beta+(j : R)*alpha-(m : R) ∧ beta+(j : R)*alpha-(m : R) ≤ eps)) :
    (q : R)*eps < 1 := by
  by_cases ht : (q : R)*eps < 1
  · exact ht
  exfalso
  have qpos : 0<q := by omega
  have npos : 0<N := by omega
  have qr := ic.strict 0 q qpos
  have Nr := ic.strict 0 N npos
  simp [Ring.intCast_zero] at qr Nr
  obtain ⟨k,hk0,hk1⟩ := ic.nearest ((q : R)*beta)
  obtain ⟨j,m,hj0,hjq,heq⟩ := choose_lattice_slice p q a b k qpos hbez
  have hjN : j<N := by omega
  have heqR := congrArg (fun t : Int => (t : R)) heq
  simp [Ring.intCast_add,Ring.intCast_mul] at heqR
  have jnn := ic.ordered 0 j hj0
  simp [Ring.intCast_zero] at jnn
  have jqr := ic.ordered j q (by omega)
  have hm0 := multiply_bounds (N : R) (2*((q : R)*beta-(k : R))) 1 (by grind only) hk0 hk1
  have hm1 := multiply_bounds (2*(j : R)) ((N : R)*((q : R)*alpha-(p : R))) 1
    (by grind only) herr0 herr1
  let sc : R := 2*(q : R)*(N : R)
  have scp0 := OrderedRing.mul_pos (by grind only : (0:R)<2) qr
  have scp : 0<sc := OrderedRing.mul_pos scp0 Nr
  have heqerr : sc*(beta+(j : R)*alpha-(m : R)) =
      (N : R)*(2*((q : R)*beta-(k : R)))+
      (2*(j : R))*((N : R)*((q : R)*alpha-(p : R))) := by dsimp [sc]; grind only
  have qeps : 1 ≤ (q : R)*eps := by grind only
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right qeps (by grind only : 0 ≤ (N : R))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left heps (by grind only : 0 ≤ (q : R))
  have hsum : (N : R)+2*(j : R) ≤ sc*eps := by dsimp [sc]; grind only
  have hlo : -(sc*eps) ≤ sc*(beta+(j : R)*alpha-(m : R)) := by
    obtain ⟨h00,_⟩ := hm0
    obtain ⟨h10,_⟩ := hm1
    grind only
  have hhi : sc*(beta+(j : R)*alpha-(m : R)) ≤ sc*eps := by
    obtain ⟨_,h01⟩ := hm0
    obtain ⟨_,h11⟩ := hm1
    grind only
  exact miss j m hj0 hjN (cross_cancel sc _ eps scp hlo hhi)

#print axioms choose_lattice_slice
#print axioms literal_slices
#print axioms denominator_small
def normalSq (p q : Int) : R := (p : R)*(p : R)+(q : R)*(q : R)

private theorem sq_nonneg (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  have hn : 0 ≤ -x := by grind only
  have hh := OrderedRing.mul_nonneg hn hn
  grind only

private theorem sq_mono {x y : R} (hx : 0 ≤ x) (hxy : x≤y) : x*x ≤ y*y := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hxy hx
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hxy (by grind only : 0 ≤ y)
  grind only

private theorem signed_sq_bound (x b : R) (h0 : -b ≤ x) (h1 : x ≤ b) : x*x ≤ b*b := by
  by_cases hx : 0 ≤ x
  · exact sq_mono hx h1
  have hr := sq_mono (by grind only : 0 ≤ -x) (by grind only : -x ≤ b)
  grind only

/-- The short-normal lemma in the major-axis chart. The literal integer normal
is (-p,q), with q≥1. Its Euclidean length bound is written after squaring,
and its projection bound after multiplying by L. -/
theorem short_normal_from_missed_segment
    (ic : IntegerCoordinates R) (dirichlet : ReducedDirichlet R)
    (x y L ex ey alpha eps : R)
    (hL : 0 ≤ L) (he0 : 0 < eps) (he1 : eps ≤ 1) (hLe : 6 ≤ L*eps)
    (hx0 : 2 ≤ 3*ex) (hx1 : ex ≤ 1) (hy : ey=ex*alpha)
    (ha0 : -1 ≤ alpha) (ha1 : alpha ≤ 1)
    (miss : Misses x y alpha (L*ex) eps) :
    ∃ p q : Int, 1≤q ∧ (1:R)≤normalSq (-p) q ∧
      eps*eps*normalSq (-p) q ≤ 9 ∧
      -2 ≤ L*(((-p : Int) : R)*ex+(q : R)*ey) ∧
      L*(((-p : Int) : R)*ex+(q : R)*ey) ≤ 2 := by
  obtain ⟨k,hkc0,hkc1⟩ := ic.ceil x
  obtain ⟨N,hf0,hf1⟩ := ic.floor (L*ex)
  have hL6 : 6 ≤ L := by
    have hh := OrderedRing.mul_le_mul_of_nonneg_left he1 hL
    grind only
  have hLN : L ≤ 2*(N : R) := by
    have hxL := OrderedRing.mul_le_mul_of_nonneg_left hx0 hL
    grind only
  have Nr : 1 ≤ (N : R) := by grind only
  have Npos : 0 < N := by
    by_cases h : 0<N
    · exact h
    have h0 := ic.ordered N 0 (by omega)
    simp [Ring.intCast_zero] at h0
    grind only
  have Ne : 2 ≤ (N : R)*eps := by
    have hh := OrderedRing.mul_le_mul_of_nonneg_right hLN (by grind only : 0 ≤ eps)
    grind only
  obtain ⟨p,q,a,b,hq,hqN,hbez,herr0,herr1⟩ := dirichlet alpha N Npos
  let beta := y+alpha*((k : R)-x)
  have hmiss (j m : Int) (hj0 : 0≤j) (hjN : j<N) :
      ¬(-eps ≤ beta+(j : R)*alpha-(m : R) ∧ beta+(j : R)*alpha-(m : R) ≤ eps) := by
    obtain ⟨h1,h2⟩ := literal_slices ic x (L*ex) k N j hkc0 hkc1 hf0 hj0 hjN
    have hh := miss (k+j) m h1 h2
    intro hm
    apply hh
    rw [Ring.intCast_add]
    dsimp [beta] at hm
    grind only
  have hqe := denominator_small ic N p q a b alpha beta eps hq hqN hbez herr0 herr1 Ne hmiss
  have hqr := ic.ordered 1 q hq
  simp [Ring.intCast_one] at hqr
  have qnn : 0 ≤ (q : R) := by grind only
  have eNN : 0 ≤ eps := by grind only
  have err := cross_cancel (N : R) ((q : R)*alpha-(p : R)) 1 (by grind only)
    (by grind only) (by grind only)
  obtain ⟨haq0,haq1⟩ := multiply_bounds (q : R) alpha 1 qnn ha0 ha1
  have hp0 : -(2*(q : R)) ≤ (p : R) := by grind only
  have hp1 : (p : R) ≤ 2*(q : R) := by grind only
  obtain ⟨hpE0,hpE1⟩ := multiply_bounds eps (p : R) (2*(q : R)) eNN hp0 hp1
  have qs := sq_mono (by grind only : 0 ≤ (1:R)) hqr
  have hqn := OrderedRing.mul_nonneg eNN qnn
  have hqn2 := sq_mono hqn (by grind only : eps*(q : R) ≤ 1)
  have hpn2 := signed_sq_bound (eps*(p : R)) (2:R) (by grind only) (by grind only)
  have hn1 : (1 : R) ≤ normalSq (-p) q := by
    unfold normalSq
    rw [Ring.intCast_neg]
    have hh := sq_nonneg (p : R)
    grind only
  have hn9 : eps*eps*normalSq (-p) q ≤ 9 := by
    unfold normalSq
    rw [Ring.intCast_neg]
    grind only
  let vdot := L*(((-p : Int) : R)*ex+(q : R)*ey)
  have vdot_eq : (N : R)*vdot = (L*ex)*((N : R)*((q : R)*alpha-(p : R))) := by
    dsimp [vdot]
    rw [Ring.intCast_neg,hy]
    grind only
  have exNN : 0 ≤ ex := by grind only
  have LX := OrderedRing.mul_nonneg hL exNN
  have LU := OrderedRing.mul_le_mul_of_nonneg_left hx1 hL
  obtain ⟨hd0,hd1⟩ := multiply_bounds (L*ex) ((N : R)*((q : R)*alpha-(p : R))) 1 LX herr0 herr1
  have vdotBd := cross_cancel (N : R) vdot 2 (by grind only) (by grind only) (by grind only)
  exact ⟨p,q,hq,hn1,hn9,vdotBd.1,vdotBd.2⟩

#print axioms short_normal_from_missed_segment

/-- Closed-tube miss condition in orthonormal grid coordinates. -/
def EuclideanMiss (x y L ex ey eps : R) : Prop :=
  ∀ (t : R) (k m : Int), 0 ≤ t → t ≤ L →
    eps*eps < (x+ex*t-(k : R))*(x+ex*t-(k : R)) + (y+ey*t-(m : R))*(y+ey*t-(m : R))

/-- A literal parameter on the segment, not a hypothesis about the slices. -/
theorem euclidean_miss_gives_slices (x y L ex ey alpha eps sx : R)
    (hx : 0<ex) (hInv : ex*sx=1) (hy : ey=ex*alpha)
    (hmiss : EuclideanMiss x y L ex ey eps) : Misses x y alpha (L*ex) eps := by
  intro k m hk0 hk1 hm
  let t := ((k : R)-x)*sx
  have htEq : ex*t=(k : R)-x := by dsimp [t]; grind only
  have ht0 : 0≤t := by
    by_cases h : 0≤t
    · exact h
    have hlt : t<0 := by grind only
    have hh := OrderedRing.mul_lt_mul_of_pos_left hlt hx
    grind only
  have ht1 : t≤L := by
    by_cases h : t≤L
    · exact h
    have hlt : L<t := by grind only
    have hh := OrderedRing.mul_lt_mul_of_pos_left hlt hx
    grind only
  have h0 : x+ex*t-(k : R)=0 := by grind only
  have h1 : y+ey*t-(m : R)=y+alpha*((k : R)-x)-(m : R) := by rw [hy]; grind only
  have h := hmiss t k m ht0 ht1
  rw [h0,h1] at h
  have hb := signed_sq_bound (y+alpha*((k : R)-x)-(m : R)) eps hm.1 hm.2
  grind only

/-- A major-axis Euclidean short normal directly from the closed-tube condition. -/
theorem short_normal_from_euclidean_miss
    (ic : IntegerCoordinates R) (dirichlet : ReducedDirichlet R)
    (x y L ex ey alpha eps sx : R)
    (hL : 0 ≤ L) (he0 : 0 < eps) (he1 : eps ≤ 1) (hLe : 6 ≤ L*eps)
    (hx0 : 2 ≤ 3*ex) (hx1 : ex ≤ 1) (hy : ey=ex*alpha) (hInv : ex*sx=1)
    (ha0 : -1 ≤ alpha) (ha1 : alpha ≤ 1)
    (miss : EuclideanMiss x y L ex ey eps) :
    ∃ p q : Int, 1≤q ∧ (1:R)≤normalSq (-p) q ∧
      eps*eps*normalSq (-p) q ≤ 9 ∧
      -2 ≤ L*(((-p : Int) : R)*ex+(q : R)*ey) ∧
      L*(((-p : Int) : R)*ex+(q : R)*ey) ≤ 2 := by
  have hx : 0<ex := by grind only
  exact short_normal_from_missed_segment ic dirichlet _ _ _ _ _ _ _ hL he0 he1 hLe hx0 hx1 hy
    ha0 ha1 (euclidean_miss_gives_slices _ _ _ _ _ _ _ _ hx hInv hy miss)

/-- Geometry transfer in an exact common orthonormal frame: an isometric
rotation preserves squared length and turns the local projection into the
common projection. The inverse frame acts on the direction, not the normal. -/
theorem rotate_normal_back (c s p q bx bY : R) (hrot : c*c+s*s=1) :
    (c*p-s*q)*(c*p-s*q)+(s*p+c*q)*(s*p+c*q)=p*p+q*q ∧
    (c*p-s*q)*bx+(s*p+c*q)*bY=p*(c*bx+s*bY)+q*(-s*bx+c*bY) := by
  grind

/-- Coordinates for the 60° and 120° rotation can be checked without any
trigonometric library: their inverse cosine values are ±1/2 and s = √3. -/
theorem sixty_and_hundred_twenty_unit (c s t : R) (hs : t*t=3)
    (hc : 2*c=1 ∨ 2*c=-(1:R)) (hs' : 2*s=t) : c*c+s*s=1 := by
  have hS : (2*s)*(2*s)=(3:R) := by rwa [hs']
  have hC : (2*c)*(2*c)=(1:R) := by rcases hc with h|h <;> rw [h] <;> grind only
  grind only

private theorem signed_product {a b A B : R} (hA : 0≤A) (ha0 : -A≤a) (ha1 : a≤A)
    (hb0 : -B≤b) (hb1 : b≤B) : -(A*B)≤a*b ∧ a*b≤A*B := by
  by_cases h : 0≤b
  · obtain ⟨h1,h2⟩ := multiply_bounds b a A h ha0 ha1
    have hh := OrderedRing.mul_le_mul_of_nonneg_right hb1 hA
    grind only
  · have hn : 0≤-b := by grind only
    obtain ⟨h1,h2⟩ := multiply_bounds (-b) a A hn ha0 ha1
    have hnb : -b≤B := by grind only
    have hh := OrderedRing.mul_le_mul_of_nonneg_right hnb hA
    grind only

private theorem square_le_implies_signed {x r : R} (hr : 0≤r) (hx : x*x≤r*r) : -r≤x ∧ x≤r := by
  have helper (u : R) (hu : u*u≤r*r) : u≤r := by
    by_cases h : u≤r
    · exact h
    have hlt : r<u := by grind only
    have hu0 : 0<u := by grind only
    have h0 := OrderedRing.mul_lt_mul_of_pos_right hlt hu0
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (by grind only : r≤u) hr
    grind only
  have hp := helper x hx
  have hn := helper (-x) (by grind only)
  grind only

/-- The pair estimate consumed by SquareGridUpper: both signed inequalities
for twice the common determinant, before inserting the algebraic rotations. -/
theorem doubled_determinant_from_short_normals (ex ey ax ay bx bY ra rb L : R)
    (he : ex*ex+ey*ey=1) (hra : 0≤ra) (hrb : 0≤rb)
    (ha : ax*ax+ay*ay=ra*ra) (hb : bx*bx+bY*bY=rb*rb)
    (ha0 : -2≤L*(ax*ex+ay*ey)) (ha1 : L*(ax*ex+ay*ey)≤2)
    (hb0 : -2≤L*(bx*ex+bY*ey)) (hb1 : L*(bx*ex+bY*ey)≤2) :
    -(4*(ra+rb))≤L*(2*(ax*bY-ay*bx)) ∧ L*(2*(ax*bY-ay*bx))≤4*(ra+rb) := by
  let pa := ax*ex+ay*ey
  let pb := bx*ex+bY*ey
  let ta := ex*ay-ey*ax
  let tb := ex*bY-ey*bx
  have hTa : ta*ta≤ra*ra := by
    have hh := sq_nonneg pa
    have hid : pa*pa+ta*ta=ra*ra := by dsimp [pa,ta]; grind only
    grind only
  have hTb : tb*tb≤rb*rb := by
    have hh := sq_nonneg pb
    have hid : pb*pb+tb*tb=rb*rb := by dsimp [pb,tb]; grind only
    grind only
  obtain ⟨hat0,hat1⟩ := square_le_implies_signed hra hTa
  obtain ⟨hbt0,hbt1⟩ := square_le_implies_signed hrb hTb
  have two : (0:R)≤2 := by grind only
  obtain ⟨hp0,hp1⟩ := signed_product two ha0 ha1 hbt0 hbt1
  obtain ⟨hq0,hq1⟩ := signed_product two hb0 hb1 hat0 hat1
  have hd : pa*tb-pb*ta=ax*bY-ay*bx := by dsimp [pa,pb,ta,tb]; grind only
  rw [← hd]
  change -(2*rb)≤L*pa*tb at hp0
  change L*pa*tb≤2*rb at hp1
  change -(2*ra)≤L*pb*ta at hq0
  change L*pb*ta≤2*ra at hq1
  grind only

#print axioms euclidean_miss_gives_slices
#print axioms short_normal_from_euclidean_miss
#print axioms rotate_normal_back
#print axioms sixty_and_hundred_twenty_unit
#print axioms doubled_determinant_from_short_normals

/-- Closed-tube missed segments are invariant under swapping the two grid
coordinates or reversing the sign of the first coordinate. -/
theorem swap_miss (x y L ex ey eps : R) (h : EuclideanMiss x y L ex ey eps) :
    EuclideanMiss y x L ey ex eps := by
  intro t k m ht hL
  have hh := h t m k ht hL
  grind only

theorem reflect_miss (x y L ex ey eps : R) (h : EuclideanMiss x y L ex ey eps) :
    EuclideanMiss (-x) y L (-ex) ey eps := by
  intro t k m ht hL
  have hh := h t (-k) m ht hL
  rw [Ring.intCast_neg] at hh
  grind only

def IsShort (ex ey L eps : R) (p q : Int) : Prop :=
  (1:R) ≤ normalSq p q ∧ eps*eps*normalSq p q ≤ 9 ∧
  -2 ≤ L*((p : R)*ex+(q : R)*ey) ∧ L*((p : R)*ex+(q : R)*ey) ≤ 2

private theorem swap_normal (ex ey L eps : R) (p q : Int)
    (h : IsShort ey ex L eps p q) : IsShort ex ey L eps q p := by
  simp [IsShort,normalSq] at *
  grind only

private theorem reflect_normal (ex ey L eps : R) (p q : Int)
    (h : IsShort (-ex) ey L eps p q) : IsShort ex ey L eps (-p) q := by
  simp [IsShort,normalSq,Ring.intCast_neg] at *
  grind only

private theorem positive_major_axis (e f : R) (hunit : e*e+f*f=1)
    (h0 : -e≤f) (h1 : f≤e) : 2≤3*e ∧ e≤1 := by
  have h0e : 0≤e := by grind only
  have hsq := signed_sq_bound f e h0 h1
  have fsq := sq_nonneg f
  have eSqLe : e*e≤(1:R)*(1:R) := by grind only
  have eLe := (square_le_implies_signed (by grind only : 0≤(1:R)) eSqLe).2
  refine ⟨?_,eLe⟩
  by_cases h : 2≤3*e
  · exact h
  have hSmall : 3*e ≤ (2:R) := by grind only
  have eq := sq_mono (by grind only : 0≤3*e) hSmall
  grind only

private theorem major_axis_extract (ic : IntegerCoordinates R) (dir : ReducedDirichlet R)
    (x y L ex ey eps : R) (hunit : ex*ex+ey*ey=1)
    (hL : 0≤L) (he0 : 0<eps) (he1 : eps≤1) (hLe : 6≤L*eps)
    (invert : ∀ a : R, 0<a → ∃ b : R, a*b=1)
    (hdir0 : -ex≤ey) (hdir1 : ey≤ex) (miss : EuclideanMiss x y L ex ey eps) :
    ∃ p q : Int, IsShort ex ey L eps p q := by
  obtain ⟨hx0,hx1⟩ := positive_major_axis ex ey hunit hdir0 hdir1
  have hx : 0<ex := by grind only
  obtain ⟨sx,hInv⟩ := invert ex hx
  let alpha := ey*sx
  have hy : ey=ex*alpha := by dsimp [alpha]; grind only
  have al := cross_cancel ex alpha 1 hx (by grind only) (by grind only)
  obtain ⟨p,q,_,h0,h1,h2,h3⟩ := short_normal_from_euclidean_miss ic dir x y L ex ey alpha eps sx
    hL he0 he1 hLe hx0 hx1 hy hInv al.1 al.2 miss
  exact ⟨-p,q,h0,h1,h2,h3⟩

/-- Arbitrary unit directions in a square grid, with no major-axis, sign,
slope, slice-count, or angle hypothesis. Invert is only positive division. -/
theorem short_normal_all_directions (ic : IntegerCoordinates R) (dir : ReducedDirichlet R)
    (x y L ex ey eps : R) (hunit : ex*ex+ey*ey=1)
    (hL : 0≤L) (he0 : 0<eps) (he1 : eps≤1) (hLe : 6≤L*eps)
    (invert : ∀ a : R, 0<a → ∃ b : R, a*b=1) (miss : EuclideanMiss x y L ex ey eps) :
    ∃ p q : Int, IsShort ex ey L eps p q := by
  by_cases a : -ex≤ey ∧ ey≤ex
  · exact major_axis_extract ic dir _ _ _ _ _ _ hunit hL he0 he1 hLe invert a.1 a.2 miss
  by_cases b : ex≤ey ∧ ey≤-ex
  · obtain ⟨p,q,h⟩ := major_axis_extract ic dir (-x) y L (-ex) ey eps (by grind only)
      hL he0 he1 hLe invert (by grind only) b.2 (reflect_miss _ _ _ _ _ _ miss)
    exact ⟨-p,q,reflect_normal _ _ _ _ _ _ h⟩
  have sm := swap_miss _ _ _ _ _ _ miss
  by_cases c : -ey≤ex ∧ ex≤ey
  · obtain ⟨p,q,h⟩ := major_axis_extract ic dir y x L ey ex eps (by grind only)
      hL he0 he1 hLe invert c.1 c.2 sm
    exact ⟨q,p,swap_normal _ _ _ _ _ _ h⟩
  have hd0 : -(-ey)≤ex := by grind only
  have hd1 : ex≤-ey := by grind only
  obtain ⟨p,q,h⟩ := major_axis_extract ic dir (-y) x L (-ey) ex eps (by grind only)
    hL he0 he1 hLe invert hd0 hd1 (reflect_miss _ _ _ _ _ _ sm)
  have h' := reflect_normal _ _ _ _ _ _ h
  exact ⟨q,-p,swap_normal _ _ _ _ _ _ h'⟩

#print axioms short_normal_all_directions

/-- An actual normal for any translated rotated square grid. x and y are the
initial point in that grid's local translated coordinates; bx, bY are the
world direction. The normal is returned in the literal rotated integer lattice. -/
theorem short_normal_rotated_grid (ic : IntegerCoordinates R) (dir : ReducedDirichlet R)
    (x y L bx bY eps c s : R) (hrot : c*c+s*s=1) (hu : bx*bx+bY*bY=1)
    (hL : 0≤L) (he0 : 0<eps) (he1 : eps≤1) (hLe : 6≤L*eps)
    (invert : ∀ a : R, 0<a → ∃ b : R, a*b=1)
    (miss : EuclideanMiss x y L (c*bx+s*bY) (-s*bx+c*bY) eps) :
    ∃ p q : Int,
      let nx := c*(p : R)-s*(q : R)
      let ny := s*(p : R)+c*(q : R)
      (1:R)≤nx*nx+ny*ny ∧ eps*eps*(nx*nx+ny*ny)≤9 ∧
      -2≤L*(nx*bx+ny*bY) ∧ L*(nx*bx+ny*bY)≤2 := by
  have hw := (rotate_normal_back c (-s) bx bY bx bY (by grind only)).1
  have hu' : (c*bx+s*bY)*(c*bx+s*bY)+(-s*bx+c*bY)*(-s*bx+c*bY)=1 := by grind only
  obtain ⟨p,q,h⟩ := short_normal_all_directions ic dir x y L _ _ eps hu' hL he0 he1 hLe invert miss
  obtain ⟨h0,h1,h2,h3⟩ := h
  obtain ⟨e0,e1⟩ := rotate_normal_back c s (p : R) (q : R) bx bY hrot
  refine ⟨p,q,?_⟩
  dsimp
  rw [e1,e0]
  exact ⟨h0,h1,h2,h3⟩

#print axioms short_normal_rotated_grid

end OSP.SquareGridShortNormals
