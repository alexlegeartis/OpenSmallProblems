import Init
set_option linter.unusedSectionVars false

namespace OSP.BellmanRhombus
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

abbrev Pt (R : Type) := R × R

def dot (a b : Pt R) : R := a.1*b.1+a.2*b.2

def negate [Neg R] (p : Pt R) : Pt R := (-p.1,-p.2)

def lengthSq (p : Pt R) : R := dot p p

def unit (p : Pt R) : Prop := lengthSq p=1

noncomputable def mag (u : R) : R := by
  classical
  exact if u<0 then -u else u

private theorem square_lt (x y : R) (hx : 0≤x) (hxy : x<y) : x*x<y*y := by
  have h1 : x≤y := by grind only
  have hp : 0<y := by grind only
  have ha := OrderedRing.mul_le_mul_of_nonneg_right h1 hx
  have hb := OrderedRing.mul_lt_mul_of_pos_left hxy hp
  grind only

private theorem mag_nonneg (x : R) : 0≤mag x := by unfold mag; split <;> grind only
private theorem mag_sq (x : R) : mag x * mag x=x*x := by unfold mag; split <;> grind only
private theorem mag_neg (x : R) : mag (-x)=mag x := by unfold mag; split <;> split <;> grind only
private theorem le_mag (x : R) : x≤mag x := by unfold mag; split <;> grind only

/-- Width support estimate on one unit normal with |horizontal coordinate|≥s. -/
theorem angular_support (s c x y : R) (s0 : 0≤s) (c0 : 0≤c)
    (hsc : s*s+c*c=1) (hx : s≤x) (hy : 0≤y) (hxy : x*x+y*y=1) :
    1+s≤(1+s)*x+c*y := by
  have hx0 : 0≤x := by grind only
  have Y : 0≤y*y := OrderedRing.mul_nonneg hy hy
  have hx1 : x≤1 := by
    by_cases good : x≤1
    · exact good
    have bad := square_lt (1:R) x (by grind only) (by grind only)
    grind only
  have hP : 0≤2*(1+s)*(1-x)*(x-s) := by
    apply OrderedRing.mul_nonneg _ (by grind only)
    apply OrderedRing.mul_nonneg _ (by grind only)
    apply OrderedRing.mul_nonneg (by grind only) (by grind only)
  have hE : (c*y)*(c*y)-((1+s)*(1-x))*((1+s)*(1-x))=
      2*(1+s)*(1-x)*(x-s) := by
    calc
      _ = c*c*(y*y)-((1+s)*(1-x))*((1+s)*(1-x)) := by grind only
      _ = (1-s*s)*(1-x*x)-((1+s)*(1-x))*((1+s)*(1-x)) := by
        have e1 : c*c=1-s*s := by grind only
        have e2 : y*y=1-x*x := by grind only
        rw [e1,e2]
      _ = _ := by grind only
  have hcy : 0≤c*y := OrderedRing.mul_nonneg c0 hy
  by_cases good : (1+s)*(1-x)≤c*y
  · grind only
  · have bad := square_lt (c*y) ((1+s)*(1-x)) hcy (by grind only)
    grind only


private theorem neg_le_mag (x : R) : -x≤mag x := by
  simpa only [mag_neg] using le_mag (-x)

private theorem mag_mul (x y : R) : mag (x*y)=mag x*mag y := by
  unfold mag
  split <;> split <;> split <;>
    first | (have hh := OrderedRing.mul_nonneg (show 0≤x by grind only) (show 0≤y by grind only); grind only)
          | (have hh := OrderedRing.mul_nonneg (show 0≤-x by grind only) (show 0≤-y by grind only); grind only)
          | (have hh := OrderedRing.mul_nonneg (show 0≤-x by grind only) (show 0≤y by grind only); grind only)
          | (have hh := OrderedRing.mul_nonneg (show 0≤x by grind only) (show 0≤-y by grind only); grind only)
          | grind only

private theorem mag_add (x y : R) : mag (x+y)≤mag x+mag y := by
  have p := le_mag x
  have q := le_mag y
  have r := neg_le_mag x
  have s := neg_le_mag y
  by_cases h : x+y<0
  · rw [mag,if_pos h]; grind only
  · rw [mag,if_neg h]; grind only

private theorem square_lt_imp (x y : R) (hx : 0≤x) (hy : 0≤y) (h : x*x<y*y) : x<y := by
  by_cases ok : x<y
  · exact ok
  have p := OrderedRing.mul_le_mul_of_nonneg_right (show y≤x by grind only) hy
  have q := OrderedRing.mul_le_mul_of_nonneg_left (show y≤x by grind only) hx
  grind only

private theorem small_product (a b s : R) (a0 : 0≤a) (s0 : 0<s) (ha : a<s) (hb : b<s) : a*b<s*s := by
  have p := OrderedRing.mul_lt_mul_of_pos_right ha s0
  have q := OrderedRing.mul_le_mul_of_nonneg_left (show b≤s by grind only) a0
  grind only

private theorem large_product (a b s : R) (s0 : 0≤s) (ha : s<a) (hb : s<b) : s*s<a*b := by
  have b0 : 0<b := by grind only
  have p := OrderedRing.mul_lt_mul_of_pos_right ha b0
  have q := OrderedRing.mul_le_mul_of_nonneg_left (show s≤b by grind only) s0
  grind only

theorem normals_separate (s c : R) (u v : Pt R) (s0 : 0<s) (c0 : 0≤c)
    (hsc : s*s+c*c=1) (hu : unit u) (hv : unit v) (hd : mag (dot u v)=1-2*s*s) :
    s≤mag u.1 ∨ s≤mag v.1 := by
  rcases u with ⟨x,y⟩; rcases v with ⟨z,w⟩
  simp only [unit,lengthSq,dot] at hu hv hd
  by_cases hx : s≤mag x
  · exact Or.inl hx
  by_cases hz : s≤mag z
  · exact Or.inr hz
  exfalso
  have cx : mag x<s := by grind only
  have cz : mag z<s := by grind only
  have hx2 := square_lt (mag x) s (mag_nonneg x) cx
  have hz2 := square_lt (mag z) s (mag_nonneg z) cz
  rw [mag_sq] at hx2 hz2
  have ay : c<mag y := by
    apply square_lt_imp _ _ c0 (mag_nonneg y)
    rw [mag_sq]
    clear hz2 hv hd cz cx hx hz
    grind only
  have aw : c<mag w := by
    apply square_lt_imp _ _ c0 (mag_nonneg w)
    rw [mag_sq]
    clear hx2 hu hd cz cx hx hz
    grind only
  have upper := small_product (mag x) (mag z) s (mag_nonneg x) s0 cx cz
  have lower := large_product (mag y) (mag w) c c0 ay aw
  have bound := mag_add (x*z+y*w) (-(x*z))
  have key : (x*z+y*w)+ -(x*z)=y*w := by grind only
  rw [key,mag_neg,mag_mul y w,mag_mul x z,hd] at bound
  clear hx hz cx cz hx2 hz2 hu hv hd ay aw key
  grind only



structure Placement (R : Type) [CommRing R] where
  row0 : Pt R
  row1 : Pt R
  loc : Pt R
  row0Norm : dot row0 row0=1
  row1Norm : dot row1 row1=1
  rowOrth : dot row0 row1=0

def placed (F : Placement R) (p : Pt R) : Pt R :=
  (F.loc.1+dot F.row0 p,F.loc.2+dot F.row1 p)

def pull (F : Placement R) (n : Pt R) : Pt R :=
  (n.1*F.row0.1+n.2*F.row1.1,n.1*F.row0.2+n.2*F.row1.2)

theorem pull_preserves (F : Placement R) (n m : Pt R) : dot (pull F n) (pull F m)=dot n m := by
  calc
    _ = n.1*m.1*dot F.row0 F.row0+n.2*m.2*dot F.row1 F.row1+
        (n.1*m.2+n.2*m.1)*dot F.row0 F.row1 := by simp only [pull,dot]; grind only
    _ = _ := by rw [F.row0Norm,F.row1Norm,F.rowOrth]; simp only [dot]; grind only

theorem projection_placement (F : Placement R) (n p : Pt R) :
    dot n (placed F p)=dot n F.loc+dot (pull F n) p := by simp only [dot,placed,pull]; grind only

/-- Normalized 4-vertex path of scale lambda; t is r/2 so no division is needed. -/
def turns (s c r t L : R) : List (Pt R) :=
    [(-L*(t+r*s),L*r*c),(-L*t,0),(L*t,0),(L*(t+r*s),L*r*c)]

/-- Intersection of the two opposite strip pairs, each of width s. -/
def rhombus (s c : R) (p : Pt R) : Prop :=
    mag (2*dot (s,c) p)≤s ∧ mag (2*dot (s,-c) p)≤s

private theorem width_bound (s c r t L k : R) (n : Pt R) (ht : 2*t=r)
    (side : ∀ p ∈ turns s c r t L, mag (2*(k+dot n p))≤s) :
    L*r*((1+s)*mag n.1+c*mag n.2)≤s := by
  rcases n with ⟨x,y⟩
  have lo (v : R) (h : mag v≤s) : -s≤v := by have hh := neg_le_mag v; grind only
  have hi (v : R) (h : mag v≤s) : v≤s := by have hh := le_mag v; grind only
  have A := side (-L*(t+r*s),L*r*c) (by simp [turns])
  have B := side (-L*t,0) (by simp [turns])
  have C := side (L*t,0) (by simp [turns])
  have D := side (L*(t+r*s),L*r*c) (by simp [turns])
  have Al := lo _ A; have Ah := hi _ A
  have Bl := lo _ B; have Bh := hi _ B
  have Cl := lo _ C; have Ch := hi _ C
  have Dl := lo _ D; have Dh := hi _ D
  simp only [dot] at Al Ah Bl Bh Cl Ch Dl Dh
  by_cases X : x<0 <;> by_cases Y : y<0
  · have he : L*r*((1+s)*(-x)+c*(-y)) = (k+x*(-L*t))-(k+x*(L*(t+r*s))+y*(L*r*c)) := by
      rw [← ht]; grind only
    simp only [mag,if_pos X,if_pos Y]
    rw [he]
    clear Al Ah Bl Cl Ch Dh A B C D
    grind only
  · have he : L*r*((1+s)*(-x)+c*y) = (k+x*(-L*(t+r*s))+y*(L*r*c))-(k+x*(L*t)) := by
      rw [← ht]; grind only
    simp only [mag,if_pos X,if_neg Y]
    rw [he]
    clear Al Bh Bl Ch Dl Dh A B C D
    grind only
  · have he : L*r*((1+s)*x+c*(-y)) = (k+x*(L*t))-(k+x*(-L*(t+r*s))+y*(L*r*c)) := by
      rw [← ht]; grind only
    simp only [mag,if_neg X,if_pos Y]
    rw [he]
    clear Ah Bh Bl Dl Dh A B C D
    grind only
  · have he : L*r*((1+s)*x+c*y) = (k+x*(L*(t+r*s))+y*(L*r*c))-(k+x*(-L*t)) := by
      rw [← ht]; grind only
    simp only [mag,if_neg X,if_neg Y]
    rw [he]
    clear Al Ah Cl Ch Dl A B C D
    grind only


/-- Actual affine placements, arbitrary translations and reflections. -/
theorem scaled_turns_cannot_fit (s c r t L : R)
    (s0 : 0<s) (c0 : 0≤c) (hs : 2*s<1) (unitSC : s*s+c*c=1)
    (hr : r*(1+s)=s) (ht : 2*t=r) (scale : 1<L)
    (F : Placement R) : ¬ (∀ p ∈ turns s c r t L, rhombus s c (placed F p)) := by
  intro fit
  let u := pull F (s,c)
  let v := pull F (s,-c)
  have un : unit u := by
    change dot (pull F (s,c)) (pull F (s,c))=1
    rw [pull_preserves]; exact unitSC
  have vn : unit v := by
    change dot (pull F (s,-c)) (pull F (s,-c))=1
    rw [pull_preserves]; simp only [dot]; grind only
  have dv : mag (dot u v)=1-2*s*s := by
    change mag (dot (pull F (s,c)) (pull F (s,-c)))=_
    rw [pull_preserves]
    have hn : s<c := by
      have sl := square_lt s 1 (by grind only) (by grind only)
      have shalf : s*s<1-s*s := by
        have hh := OrderedRing.mul_lt_mul_of_pos_right hs s0
        grind only
      apply square_lt_imp s c (by grind only) c0
      grind only
    have hc : s*s<c*c := square_lt _ _ (by grind only) hn
    have he : dot (s,c) (s,-c)=s*s-c*c := by simp only [dot]; grind only
    rw [he,mag,if_pos (by grind only)]
    grind only
  have notFitNormal (n : Pt R) (nU : unit n) (large : s≤mag n.1)
      (k : R) (nfit : ∀ p ∈ turns s c r t L, mag (2*(k+dot n p))≤s) : False := by
    have test := width_bound s c r t L k n ht nfit
    have hn : mag n.1*mag n.1+mag n.2*mag n.2=1 := by
      rw [mag_sq,mag_sq]
      exact nU
    have hsup := angular_support s c (mag n.1) (mag n.2) (by grind only) c0 unitSC large (mag_nonneg _) hn
    have r0 : 0≤r := by
      by_cases h : 0≤r
      · exact h
      have H := OrderedRing.mul_lt_mul_of_pos_right (show r<0 by grind only) (show 0<1+s by grind only)
      grind only
    have Lr : 0≤L*r := OrderedRing.mul_nonneg (by grind only) r0
    have hw := OrderedRing.mul_le_mul_of_nonneg_left hsup Lr
    have e : L*r*(1+s)=L*s := by
      calc
        _ = L*(r*(1+s)) := by grind only
        _ = _ := by rw [hr]
    rw [e] at hw
    have big := OrderedRing.mul_lt_mul_of_pos_right scale s0
    clear nfit dv un vn fit hn hsup Lr
    grind only
  rcases normals_separate s c u v s0 c0 unitSC un vn dv with H|H
  · apply notFitNormal u un H (dot (s,c) F.loc)
    intro p hp
    have ha := (fit p hp).1
    rw [projection_placement] at ha
    exact ha
  · apply notFitNormal v vn H (dot (s,-c) F.loc)
    intro p hp
    have ha := (fit p hp).2
    rw [projection_placement] at ha
    exact ha



def distanceSquared (p q : Pt R) : R := (p.1-q.1)*(p.1-q.1)+(p.2-q.2)*(p.2-q.2)

theorem turns_edge_lengths (s c r t L : R) (unitSC : s*s+c*c=1) (ht : 2*t=r) :
    distanceSquared (-L*(t+r*s),L*r*c) (-L*t,0)=(L*r)*(L*r) ∧
    distanceSquared (-L*t,0) (L*t,0)=(L*r)*(L*r) ∧
    distanceSquared (L*t,0) (L*(t+r*s),L*r*c)=(L*r)*(L*r) := by
  have hs : (L*r)*(L*r)*(s*s+c*c)=(L*r)*(L*r) := by rw [unitSC]; grind only
  constructor
  · calc
      _ = (L*r)*(L*r)*(s*s+c*c) := by simp only [distanceSquared]; grind only
      _ = _ := hs
  constructor
  · simp only [distanceSquared]; rw [← ht]; grind only
  · calc
      _ = (L*r)*(L*r)*(s*s+c*c) := by simp only [distanceSquared]; grind only
      _ = _ := hs

#print axioms turns_edge_lengths
#print axioms scaled_turns_cannot_fit
#print axioms angular_support
#print axioms normals_separate
end OSP.BellmanRhombus

namespace OSP.BellmanRhombus
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem cancelPositive (a b k : R) (p : 0<k) (h : k*a≤k*b) : a≤b := by
  by_cases good : a≤b
  · exact good
  have e := OrderedRing.mul_lt_mul_of_pos_left (show b<a by grind only) p
  grind only

private theorem mag_sum_diamond (a b s : R) :
    (mag (a+b)≤s ∧ mag (a-b)≤s) ↔ mag a+mag b≤s := by
  constructor
  · intro ⟨hp,hm⟩
    have h₁ := le_mag (a+b)
    have h₂ := neg_le_mag (a+b)
    have h₃ := le_mag (a-b)
    have h₄ := neg_le_mag (a-b)
    unfold mag
    split <;> split <;> grind only
  · intro h
    refine ⟨?_,?_⟩
    · have e := mag_add a b
      grind only
    · have e := mag_add a (-b)
      rw [mag_neg] at e
      grind only

private theorem diamond_iff (s c : R) (p : Pt R) (s0 : 0≤s) (c0 : 0≤c) :
    rhombus s c p ↔ 2*s*mag p.1+2*c*mag p.2≤s := by
  have he : 2*dot (s,c) p=2*s*p.1+2*c*p.2 := by simp only [dot]; grind only
  have hf : 2*dot (s,-c) p=2*s*p.1-2*c*p.2 := by simp only [dot]; grind only
  unfold rhombus
  rw [he,hf,mag_sum_diamond,mag_mul (2*s),mag_mul (2*c)]
  have hs : ¬2*s<0 := by grind only
  have hc : ¬2*c<0 := by grind only
  simp only [mag,if_neg hs,if_neg hc]

/-- Containment of the 60-degree rhombus in every larger-angle rhombus. -/
theorem rhombus_monotone (s c S C : R) (p : Pt R) (hs : 0<s) (hc : 0≤c)
    (hS : s≤S) (hC : 0≤C) (h1 : s*s+c*c=1) (h2 : S*S+C*C=1)
    (hp : rhombus s c p) : rhombus S C p := by
  have s0 : 0≤s := by grind only
  have S0 : 0≤S := by grind only
  have hss := OrderedRing.mul_le_mul_of_nonneg_right hS s0
  have hSS := OrderedRing.mul_le_mul_of_nonneg_left hS S0
  have cC : C≤c := by
    by_cases ok : C≤c
    · exact ok
    have bad := square_lt c C hc (by grind only)
    grind only
  have hm : s*C≤S*c := by
    have hp₁ := OrderedRing.mul_le_mul_of_nonneg_right hS hC
    have hp₂ := OrderedRing.mul_le_mul_of_nonneg_left cC S0
    grind only
  have d := (diamond_iff s c p s0 hc).mp hp
  apply (diamond_iff S C p S0 hC).mpr
  apply cancelPositive _ _ s hs
  have m := OrderedRing.mul_le_mul_of_nonneg_right hm (by have h := mag_nonneg p.2; grind only : 0≤2*mag p.2)
  have q := OrderedRing.mul_le_mul_of_nonneg_left d S0
  grind only

private theorem diamond_one (s c : R) (p : Pt R) (hs : 0<s) (hc : s≤c)
    (hp : rhombus s c p) : 2*(mag p.1+mag p.2)≤1 := by
  have m := (diamond_iff s c p (by grind only) (by grind only)).mp hp
  have h := OrderedRing.mul_le_mul_of_nonneg_right hc (by have h := mag_nonneg p.2; grind only : 0≤2*mag p.2)
  apply cancelPositive _ _ s hs
  grind only

theorem diameter_bound (s c : R) (p q : Pt R) (hs : 0<s) (hc : s≤c)
    (hp : rhombus s c p) (hq : rhombus s c q) : distanceSquared p q≤1 := by
  have P := diamond_one s c p hs hc hp
  have Q := diamond_one s c q hs hc hq
  let a := mag (p.1-q.1)
  let b := mag (p.2-q.2)
  have ha : 0≤a := mag_nonneg _
  have hb : 0≤b := mag_nonneg _
  have hA : a≤mag p.1+mag q.1 := by
    have e := mag_add p.1 (-q.1)
    rw [mag_neg] at e
    change mag (p.1-q.1)≤_
    rw [show p.1-q.1=p.1+ -q.1 by grind only]
    exact e
  have hB : b≤mag p.2+mag q.2 := by
    have e := mag_add p.2 (-q.2)
    rw [mag_neg] at e
    change mag (p.2-q.2)≤_
    rw [show p.2-q.2=p.2+ -q.2 by grind only]
    exact e
  have ht : a+b≤1 := by grind only
  have he : distanceSquared p q=a*a+b*b := by
    dsimp [a,b]; rw [mag_sq,mag_sq]; rfl
  have hAB : 0≤a*b := OrderedRing.mul_nonneg ha hb
  have hs₁ := OrderedRing.mul_le_mul_of_nonneg_right ht (show 0≤a+b by grind only)
  have hs₂ := OrderedRing.mul_le_mul_of_nonneg_left ht (show 0≤(1:R) by grind only)
  rw [he]
  grind only

private theorem first_column (F : Placement R) : F.row0.1*F.row0.1+F.row1.1*F.row1.1=1 := by
  rcases F with ⟨⟨a,b⟩,⟨c,d⟩,T,e0,e1,e2⟩
  simp only [dot] at e0 e1 e2
  change a*a+c*c=1
  have ec : a*c=-(b*d) := by grind only
  calc
    _ = a*a*(a*a+b*b)+(a*c)*(a*c)+(b*c)*(b*c) := by rw [e0]; grind only
    _ = a*a+b*b*(c*c+d*d) := by rw [e0,ec]; grind only
    _ = _ := by rw [e1]; grind only

def PathBound (ell : R) (p : R → Pt R) : Prop :=
  ∀ a b, 0≤a → a≤b → b≤ell → distanceSquared (p a) (p b)≤(b-a)*(b-a)

def Fits (s c ell : R) (p : R → Pt R) : Prop :=
  ∃ F : Placement R, ∀ t, 0≤t → t≤ell → rhombus s c (placed F (p t))

def EscapeBudget (s c ell : R) : Prop := 0≤ell ∧ ∃ p, PathBound ell p ∧ ¬ Fits s c ell p

theorem straight_escape (s c ell : R) (hs : 0<s) (hc : s≤c) (hell : 1<ell) :
    EscapeBudget s c ell := by
  refine ⟨by grind only, (fun t => (t,0)),?_,?_⟩
  · intro a b _ _ _
    simp only [distanceSquared]
    grind only
  · rintro ⟨F,hFit⟩
    have h0 := hFit 0 (by grind only) (by grind only)
    have h1 := hFit ell (by grind only) (by grind only)
    have hb := diameter_bound s c _ _ hs hc h0 h1
    have eq : distanceSquared (placed F (0,0)) (placed F (ell,0))=ell*ell := by
      calc
        _ = ell*ell*(F.row0.1*F.row0.1+F.row1.1*F.row1.1) := by simp only [distanceSquared,placed,dot]; grind only
        _ = _ := by rw [first_column]; grind only
    rw [eq] at hb
    have strict := square_lt 1 ell (by grind only) hell
    grind only

/-- The sole external theorem: cover for any unit-time Euclidean 1-Lipschitz arc
by the 60-degree normalized rhombus. -/
def PooleGerriets (s60 c60 : R) : Prop := ∀ p : R → Pt R, PathBound 1 p → Fits s60 c60 1 p

noncomputable def capTime (ell t : R) : R := by classical exact if t≤ell then t else ell

private theorem cap_spec (ell a b : R) (el : 0≤ell) (ha : 0≤a) (hb : a≤b) :
    0≤capTime ell a ∧ capTime ell a≤capTime ell b ∧ capTime ell b≤ell ∧
    capTime ell b-capTime ell a≤b-a := by
  unfold capTime
  split <;> split <;> grind only

theorem large_angle_no_escape (s c s60 c60 ell : R) (s60p : 0<s60) (c60p : 0≤c60)
    (hs : s60≤s) (hc : 0≤c) (hu : s*s+c*c=1) (h60 : s60*s60+c60*c60=1)
    (cover : PooleGerriets s60 c60) (hl : ell≤1) : ¬ EscapeBudget s c ell := by
  rintro ⟨el,p,bound,esc⟩
  let q (t : R) := p (capTime ell t)
  have qb : PathBound 1 q := by
    intro a b ha hb _
    obtain ⟨e0,e1,e2,e3⟩ := cap_spec ell a b el ha hb
    have H := bound (capTime ell a) (capTime ell b) e0 e1 e2
    by_cases e : capTime ell b-capTime ell a=b-a
    · simpa [q,e] using H
    have p₀ : 0≤capTime ell b-capTime ell a := by grind only
    have lt : capTime ell b-capTime ell a<b-a := by grind only
    have h := square_lt _ _ p₀ lt
    show distanceSquared (p (capTime ell a)) (p (capTime ell b))≤(b-a)*(b-a)
    grind only
  obtain ⟨F,fit⟩ := cover q qb
  apply esc
  refine ⟨F,?_⟩
  intro t t0 tl
  have t1 : t≤1 := by grind only
  have ht := fit t t0 t1
  change rhombus s60 c60 (placed F (p (capTime ell t))) at ht
  rw [capTime,if_pos tl] at ht
  exact rhombus_monotone s60 c60 s c _ s60p c60p hs hc h60 hu ht

#print axioms straight_escape
#print axioms large_angle_no_escape
end OSP.BellmanRhombus

namespace OSP.BellmanRhombus
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem cs2 (a b c d : R) :
    (a*c+b*d)*(a*c+b*d)≤(a*a+b*b)*(c*c+d*d) := by
  have e : (a*a+b*b)*(c*c+d*d)=(a*c+b*d)*(a*c+b*d)+(a*d-b*c)*(a*d-b*c) := by grind only
  have s : 0≤(a*d-b*c)*(a*d-b*c) := by
    by_cases h : 0≤a*d-b*c
    · exact OrderedRing.mul_nonneg h h
    have hn : 0≤-(a*d-b*c) := by grind only
    have H := OrderedRing.mul_nonneg hn hn
    grind only
  grind only

private theorem squares_triangle (a b c d u v : R) (u0 : 0≤u) (v0 : 0≤v)
    (A : a*a+b*b≤u*u) (B : c*c+d*d≤v*v) :
    (a+c)*(a+c)+(b+d)*(b+d)≤(u+v)*(u+v) := by
  have ss := cs2 a b c d
  have cs : a*c+b*d≤u*v := by
    by_cases good : a*c+b*d≤u*v
    · exact good
    have vv : 0≤v*v := OrderedRing.mul_nonneg v0 v0
    have nn (x : R) : 0≤x*x := by
      by_cases h : 0≤x
      · exact OrderedRing.mul_nonneg h h
      have k : 0≤-x := by grind only
      have e := OrderedRing.mul_nonneg k k
      grind only
    have cc : 0≤c*c+d*d := by have h := nn c; have j := nn d; grind only
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right A cc
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left B (OrderedRing.mul_nonneg u0 u0)
    have h3 := square_lt (u*v) (a*c+b*d) (OrderedRing.mul_nonneg u0 v0) (by grind only)
    have h4 : (u*u)*(v*v)=(u*v)*(u*v) := by grind only
    grind only
  have e : (a+c)*(a+c)+(b+d)*(b+d)=a*a+b*b+2*(a*c+b*d)+(c*c+d*d) := by grind only
  rw [e]
  grind only

theorem bound_join_triangle (p q r : Pt R) (u v : R) (u0 : 0≤u) (v0 : 0≤v)
    (A : distanceSquared p q≤u*u) (B : distanceSquared q r≤v*v) : distanceSquared p r≤(u+v)*(u+v) := by
  have H := squares_triangle (p.1-q.1) (p.2-q.2) (q.1-r.1) (q.2-r.2) u v u0 v0 A B
  have e1 : p.1-q.1+(q.1-r.1)=p.1-r.1 := by grind only
  have e2 : p.2-q.2+(q.2-r.2)=p.2-r.2 := by grind only
  rw [e1,e2] at H
  exact H

noncomputable def joinPath (l : R) (p q : R→Pt R) (t : R) : Pt R := by
  classical
  exact if t≤l then p t else q (t-l)

theorem bound_join (l m : R) (p q : R→Pt R) (l0 : 0≤l)
    (hP : PathBound l p) (hQ : PathBound m q) (meet : p l=q 0) : PathBound (l+m) (joinPath l p q) := by
  intro a b ha hab hb
  by_cases A : a≤l <;> by_cases B : b≤l
  · rw [joinPath,if_pos A,joinPath,if_pos B]
    exact hP _ _ ha hab B
  · rw [joinPath,if_pos A,joinPath,if_neg B]
    have H1 := hP a l ha A (by grind only)
    have H2 := hQ 0 (b-l) (by grind only) (by grind only) (by grind only)
    rw [← meet] at H2
    have eq0 : b-l-0=b-l := by grind only
    rw [eq0] at H2
    have H := bound_join_triangle (p a) (p l) (q (b-l)) (l-a) (b-l) (by grind only) (by grind only) H1 H2
    have e : l-a+(b-l)=b-a := by grind only
    rwa [e] at H
  · exfalso; grind only
  · rw [joinPath,if_neg A,joinPath,if_neg B]
    have H := hQ (a-l) (b-l) (by grind only) (by grind only) (by grind only)
    have e : b-l-(a-l)=b-a := by grind only
    rwa [e] at H

def stepPath (p v : Pt R) (t : R) : Pt R := (p.1+t*v.1,p.2+t*v.2)

theorem bound_step (p v : Pt R) (l : R) (U : unit v) : PathBound l (stepPath p v) := by
  intro a b _ _ _
  have H : v.1*v.1+v.2*v.2=1 := U
  have e : distanceSquared (stepPath p v a) (stepPath p v b)=(b-a)*(b-a)*(v.1*v.1+v.2*v.2) := by
    simp only [distanceSquared,stepPath]; grind only
  rw [e,H]
  grind only


noncomputable def zigPath (s c r t L : R) : R→Pt R :=
  let d := L*r
  joinPath d (stepPath (-L*(t+r*s),L*r*c) (s,-c))
    (joinPath d (stepPath (-L*t,0) (1,0)) (stepPath (L*t,0) (s,c)))

private theorem zig_meet0 (s c r t L : R) :
    stepPath (-L*(t+r*s),L*r*c) (s,-c) (L*r)=(-L*t,0) := by
  apply Prod.ext <;> simp only [stepPath] <;> grind only

private theorem zig_meet1 (r t L : R) (ht : 2*t=r) :
    stepPath (-L*t,0) ((1:R),0) (L*r)=(L*t,0) := by
  apply Prod.ext <;> simp only [stepPath] <;> grind only

theorem zig_bound (s c r t L : R) (hd : 0≤L*r) (ht : 2*t=r) (hu : s*s+c*c=1) :
    PathBound (3*(L*r)) (zigPath s c r t L) := by
  have u0 : unit (s,-c) := by simp only [unit,lengthSq,dot]; grind only
  have u1 : unit ((1:R),0) := by simp only [unit,lengthSq,dot]; grind only
  have u2 : unit (s,c) := hu
  have q := bound_join (L*r) (L*r) _ _ hd
    (bound_step (-L*t,0) (1,0) (L*r) u1)
    (bound_step (L*t,0) (s,c) (L*r) u2) (by rw [zig_meet1 _ _ _ ht]; apply Prod.ext <;> simp only [stepPath] <;> grind only)
  have H := bound_join (L*r) (L*r+L*r) _ _ hd
    (bound_step (-L*(t+r*s),L*r*c) (s,-c) (L*r) u0) q (by
      rw [zig_meet0,joinPath,if_pos hd]
      apply Prod.ext <;> simp only [stepPath] <;> grind only)
  have e : 3*(L*r)=L*r+(L*r+L*r) := by grind only
  rw [e]
  exact H

theorem zig_visits (s c r t L : R) (hd : 0<L*r) (ht : 2*t=r) :
    ∀ p ∈ turns s c r t L, ∃ time, 0≤time ∧ time≤3*(L*r) ∧ zigPath s c r t L time=p := by
  intro p hp
  simp only [turns,List.mem_cons,List.not_mem_nil,or_false] at hp
  have hd0 : 0≤L*r := by grind only
  rcases hp with h|h|h|h
  · subst p
    refine ⟨0,by grind only,by grind only,?_⟩
    rw [zigPath,joinPath,if_pos hd0]
    apply Prod.ext <;> simp only [stepPath] <;> grind only
  · subst p
    refine ⟨L*r,hd0,by grind only,?_⟩
    rw [zigPath,joinPath,if_pos (show L*r≤L*r by grind only),zig_meet0]
  · subst p
    refine ⟨2*(L*r),by grind only,by grind only,?_⟩
    have e : 2*(L*r)-L*r=L*r := by grind only
    rw [zigPath,joinPath,if_neg (show ¬2*(L*r)≤L*r by grind only),e,
      joinPath,if_pos (show L*r≤L*r by grind only),zig_meet1 _ _ _ ht]
  · subst p
    refine ⟨3*(L*r),by grind only,by grind only,?_⟩
    have e : 3*(L*r)-L*r=2*(L*r) := by grind only
    have f : 2*(L*r)-L*r=L*r := by grind only
    rw [zigPath,joinPath,if_neg (show ¬3*(L*r)≤L*r by grind only),e,
      joinPath,if_neg (show ¬2*(L*r)≤L*r by grind only),f]
    apply Prod.ext <;> simp only [stepPath] <;> grind only

theorem scaled_zig_escape (s c r t L : R) (s0 : 0<s) (c0 : 0≤c) (hs : 2*s<1)
    (hu : s*s+c*c=1) (hr : r*(1+s)=s) (ht : 2*t=r) (scale : 1<L) (hd : 0<L*r) :
    EscapeBudget s c (3*(L*r)) := by
  refine ⟨by grind only,zigPath s c r t L,zig_bound s c r t L (by grind only) ht hu,?_⟩
  rintro ⟨F,H⟩
  apply scaled_turns_cannot_fit s c r t L s0 c0 hs hu hr ht scale F
  intro p hp
  obtain ⟨t₀,h₀,h₁,he⟩ := zig_visits s c r t L hd ht p hp
  have h := H t₀ h₀ h₁
  rwa [he] at h

#print axioms scaled_zig_escape


/-- Exact order-theoretic description of infimum; does not rely on a
floating-point proxy or on attainment at the infimum. -/
def InfimumOf (S : R → Prop) (b : R) : Prop :=
  (∀ x, S x → b≤x) ∧ ∀ a, (∀ x, S x → a≤x) → a≤b

theorem infimum_iff_approach (S : R→Prop) (b : R) :
    InfimumOf S b ↔ (∀ x, S x → b≤x) ∧ (∀ h, b<h → ∃ x, S x ∧ x<h) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro a ha
    by_cases E : ∃ x, S x ∧ x<a
    · exact E
    exfalso
    have H : ∀ x, S x → a≤x := by
      intro x hx
      by_cases k : a≤x
      · exact k
      exact False.elim (E ⟨x,hx,by grind only⟩)
    have bad := h.2 a H
    grind only
  · intro h
    refine ⟨h.1,?_⟩
    intro a lb
    by_cases e : a≤b
    · exact e
    obtain ⟨x,hx,hxa⟩ := h.2 a (by grind only)
    have k := lb x hx
    grind only

private theorem escape_existence_acute (s c r t : R) (s0 : 0<s) (c0 : 0≤c) (hs : 2*s<1)
    (hu : s*s+c*c=1) (hr : r*(1+s)=s) (ht : 2*t=r)
    (inverse : ∀ a : R, 0<a → ∃ q : R, a*q=1) :
    3*r<1 ∧ ∀ M, 3*r<M → ∃ ell, EscapeBudget s c ell ∧ ell<M := by
  have p : 0<1+s := by grind only
  have r0 : 0<r := by
    by_cases ok : 0<r
    · exact ok
    have e := OrderedRing.mul_le_mul_of_nonneg_right (show r≤0 by grind only) (show 0≤1+s by grind only)
    grind only
  have under : 3*r<1 := by
    by_cases ok : 3*r<1
    · exact ok
    have q := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤3*r by grind only) (show 0≤1+s by grind only)
    have e : (3*r)*(1+s)=3*s := by calc
      _ = 3*(r*(1+s)) := by grind only
      _ = _ := by rw [hr]
    rw [e] at q
    grind only
  refine ⟨under,?_⟩
  intro M HM
  obtain ⟨v,hv⟩ := inverse (6*r) (by grind only)
  have vp : 0<v := by
    by_cases ok : 0<v
    · exact ok
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show v≤0 by grind only) (show 0≤6*r by grind only)
    grind only
  let L : R := 1+(M-3*r)*v
  have scale : 1<L := by
    have h := OrderedRing.mul_pos (show 0<M-3*r by grind only) vp
    change 1<1+(M-3*r)*v
    grind only
  have Lr := OrderedRing.mul_pos (show 0<L by grind only) r0
  refine ⟨3*(L*r),scaled_zig_escape s c r t L s0 c0 hs hu hr ht scale Lr,?_⟩
  have e : 2*(3*(L*r))=M+3*r := by
    dsimp [L]
    calc
      _ = 6*r+(M-3*r)*((6*r)*v) := by grind only
      _ = _ := by rw [hv]; grind only
  grind only

/-- Bellman threshold in diagonal-normalized Euclidean coordinates. For
s=sin(half angle), 2*s≥1 is exactly the upper-angle range. The two
alternatives use actual time-parametrized paths and rigid placements. -/
theorem bellman_rhombus_threshold (s c s60 c60 r t : R)
    (s0 : 0<s) (sc : s≤c) (hu : s*s+c*c=1)
    (h60 : s60*s60+c60*c60=1) (hS : 2*s60=1) (c60p : 0≤c60)
    (hr : r*(1+s)=s) (ht : 2*t=r)
    (inverse : ∀ a : R, 0<a → ∃ q : R, a*q=1)
    (gerrietsPoole : PooleGerriets s60 c60) :
    (1≤2*s → InfimumOf (EscapeBudget s c) 1 ∧ (∀ ell, EscapeBudget s c ell ↔ 1<ell)) ∧
    (2*s<1 → 3*r<1 ∧ ∀ M, 3*r<M → ∃ ell, EscapeBudget s c ell ∧ ell<M) := by
  constructor
  · intro hl
    have all : ∀ ell, EscapeBudget s c ell ↔ 1<ell := by
      intro ell
      constructor
      · intro h
        by_cases ok : 1<ell
        · exact ok
        exact False.elim (large_angle_no_escape s c s60 c60 ell (by grind only) c60p
          (by grind only) (by grind only) hu h60 gerrietsPoole (by grind only) h)
      · exact straight_escape s c ell s0 sc
    refine ⟨(infimum_iff_approach _ _).mpr ⟨?_,?_⟩,all⟩
    · intro x hx
      have hh := (all x).mp hx
      grind only
    · intro M hM
      obtain ⟨v,hv⟩ := inverse 2 (by grind only)
      let mid := (M+1)*v
      have H : 2*mid=M+1 := by
        dsimp [mid]
        calc
          _ = (M+1)*(2*v) := by grind only
          _ = _ := by rw [hv]; grind only
      have left : 1<mid := by grind only
      exact ⟨mid,(all mid).mpr left,by grind only⟩
  · intro hs
    exact escape_existence_acute s c r t s0 (by grind only) hs hu hr ht inverse

#print axioms bellman_rhombus_threshold

#print axioms bound_join
#print axioms bound_step
end OSP.BellmanRhombus
