import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import SquareGridShortNormals
import SquareGridUpper
import SquareGridPell
set_option maxHeartbeats 2500000
set_option linter.unnecessarySeqFocus false
namespace OSP.SquareGridReal
open OSP.SquareGridShortNormals
noncomputable section

abbrev P := ℝ × ℝ
def zadd (a b : P) : P := (a.1+b.1,a.2+b.2)
def zsub (a b : P) : P := (a.1-b.1,a.2-b.2)
def scl (q : ℝ) (a : P) : P := (q*a.1,q*a.2)
def dot (a b : P) : ℝ := a.1*b.1+a.2*b.2
def det (a b : P) : ℝ := a.1*b.2-a.2*b.1
def normsq (a : P) : ℝ := dot a a
def norm (a : P) : ℝ := √(normsq a)
def rot (c s : ℝ) (a : P) : P := (c*a.1-s*a.2,s*a.1+c*a.2)
def ivec (p q : ℤ) : P := (p,q)

def root3 : ℝ := √3
def R (a : P) := rot (1/2) (root3/2) a
def R2 (a : P) := rot (-1/2) (root3/2) a
theorem root3sq : root3*root3=3 := by
  rw [←pow_two]
  exact Real.sq_sqrt (by norm_num)
theorem root3pos : 0<root3 := Real.sqrt_pos.2 (by norm_num)
theorem root3lt : root3<2 := by nlinarith [root3sq,root3pos]
theorem normsq_nonneg (a : P) : 0≤normsq a := by unfold normsq dot; nlinarith [sq_nonneg a.1,sq_nonneg a.2]
theorem norm_nonneg (a : P) : 0≤norm a := Real.sqrt_nonneg _
theorem norm_mul (a : P) : norm a*norm a = normsq a := by
  rw [←pow_two]; exact Real.sq_sqrt (normsq_nonneg a)

theorem rot_normsq (c s : ℝ) (h : c*c+s*s=1) (x : P) : normsq (rot c s x)=normsq x := by
  simp [rot,normsq,dot]
  nlinarith [congrArg (fun r => r*(x.1*x.1+x.2*x.2)) h]

theorem rot_sub (c s : ℝ) (a b : P) :
    zsub (rot c s a) (rot c s b) = rot c s (zsub a b) := by
  apply Prod.ext <;> simp [rot,zsub] <;> ring
theorem rot_add (c s : ℝ) (a b : P) :
    zadd (rot c s a) (rot c s b) = rot c s (zadd a b) := by
  apply Prod.ext <;> simp [rot,zadd] <;> ring
theorem rot_scl (c s t : ℝ) (a : P) :
    scl t (rot c s a) = rot c s (scl t a) := by
  apply Prod.ext <;> simp [rot,scl] <;> ring
theorem rot_inv (c s : ℝ) (h : c*c+s*s=1) (x : P) :
    rot c s (rot c (-s) x) = x := by
  apply Prod.ext <;> simp [rot]
  · nlinarith [congrArg (fun r => r*x.1) h]
  · nlinarith [congrArg (fun r => r*x.2) h]

def point (x e : P) (t : ℝ) : P := zadd x (scl t e)

def Miss (c s : ℝ) (shift x e : P) (L ε : ℝ) : Prop :=
  ∀ t : ℝ, 0≤t → t≤L → ∀ p q : ℤ,
    ε*ε < normsq (zsub (point x e t) (zadd shift (rot c s (ivec p q))))

theorem miss_local (c s : ℝ) (hrot : c*c+s*s=1) (shift x e : P) (L ε : ℝ)
    (hm : Miss c s shift x e L ε) :
    let x' := rot c (-s) (zsub x shift)
    EuclideanMiss x'.1 x'.2 L (c*e.1+s*e.2) (-s*e.1+c*e.2) ε := by
  dsimp only
  intro t p q ht0 htL
  have h := hm t ht0 htL p q
  let x' := rot c (-s) (zsub x shift)
  let e' := rot c (-s) e
  have eq : zsub (point x e t) (zadd shift (rot c s (ivec p q))) =
      rot c s (zsub (point x' e' t) (ivec p q)) := by
    simp only [point]
    rw [←rot_sub,←rot_add,←rot_scl,show rot c s x' = zsub x shift from rot_inv c s hrot _,
      show rot c s e'=e from rot_inv c s hrot _]
    apply Prod.ext <;> simp [zsub,zadd,scl] <;> ring
  rw [eq,rot_normsq c s hrot] at h
  dsimp [normsq,dot,point,x',e',zsub,zadd,scl,ivec,rot] at h ⊢
  convert h using 1 <;> ring

theorem integer_coordinates : IntegerCoordinates ℝ where
  ordered := fun a b h => by exact_mod_cast h
  strict := fun a b h => by exact_mod_cast h
  floor := fun x => ⟨⌊x⌋,Int.floor_le _,Int.lt_floor_add_one _⟩
  ceil := fun x => ⟨⌈x⌉,Int.le_ceil _,Int.ceil_lt_add_one _⟩
  nearest := fun x => by
    have h := abs_le.mp (abs_sub_round x)
    exact ⟨round x,by linarith [h.1],by linarith [h.2]⟩

theorem all_short (dir : ReducedDirichlet ℝ) (c s : ℝ) (hrot : c*c+s*s=1)
    (shift x e : P) (L ε : ℝ) (he : normsq e=1) (hL : 0≤L)
    (hε : 0<ε) (hε1 : ε≤1) (hLe : 6≤L*ε) (miss : Miss c s shift x e L ε) :
    ∃ p q : ℤ, let z := rot c s (ivec p q)
      1≤norm z ∧ norm z≤3/ε ∧ -2≤L*dot z e ∧ L*dot z e≤2 := by
  let x' := rot c (-s) (zsub x shift)
  obtain ⟨p,q,h⟩ := short_normal_rotated_grid integer_coordinates dir x'.1 x'.2 L e.1 e.2 ε c s hrot he
    hL hε hε1 hLe (fun a h => ⟨a⁻¹,mul_inv_cancel₀ h.ne'⟩) (miss_local c s hrot shift x e L ε miss)
  let z := rot c s (ivec p q)
  obtain ⟨h0,h1,h2,h3⟩ := h
  change (1:ℝ)≤normsq z at h0
  change ε*ε*normsq z≤9 at h1
  have hn := norm_mul z
  have hh : norm z≤3/ε := (le_div_iff₀ hε).mpr (by
    by_contra! hc
    nlinarith [(mul_self_lt_mul_self (by norm_num : (0:ℝ)≤3) hc)])
  refine ⟨p,q,?_⟩
  change 1≤norm z ∧ norm z≤3/ε ∧ -2≤L*dot z e ∧ L*dot z e≤2
  exact ⟨by nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg z), norm_nonneg z],
    hh,h2,h3⟩

theorem dot_det_bound (a b : P) :
    |dot a b|≤norm a*norm b ∧ |det a b|≤norm a*norm b := by
  have ha := norm_mul a
  have hb := norm_mul b
  have e : (dot a b)^2+(det a b)^2=(norm a*norm b)^2 := by
    calc
      _ = normsq a * normsq b := by simp [dot,det,normsq]; ring
      _ = _ := by rw [←ha,←hb]; ring
  have h (x : ℝ) (hx : x^2≤(norm a*norm b)^2) : |x|≤norm a*norm b := by
    exact (abs_le_of_sq_le_sq hx (mul_nonneg (norm_nonneg a) (norm_nonneg b)))
  exact ⟨h _ (by nlinarith [sq_nonneg (det a b)]),h _ (by nlinarith [sq_nonneg (dot a b)])⟩

theorem det_bound (a b e : P) (L : ℝ) (he : normsq e=1) (hL : 0≤L)
    (ha0 : -2≤L*dot a e) (ha1 : L*dot a e≤2)
    (hb0 : -2≤L*dot b e) (hb1 : L*dot b e≤2) :
    L*|2*det a b|≤4*(norm a+norm b) := by
  obtain ⟨h0,h1⟩ := doubled_determinant_from_short_normals
    e.1 e.2 a.1 a.2 b.1 b.2 (norm a) (norm b) L
    he (norm_nonneg a) (norm_nonneg b) (norm_mul a).symm (norm_mul b).symm ha0 ha1 hb0 hb1
  rw [←abs_of_nonneg hL,←abs_mul]
  exact abs_le.mpr ⟨h0,h1⟩

theorem plane_norms (u v w : OSP.SquareGridUpper.Plane) :
    let r0 := norm (ivec u.x u.y)
    let r1 := norm (R (ivec v.x v.y))
    let r2 := norm (R2 (ivec w.x w.y))
    (OSP.SquareGridUpper.sqlen u:ℝ)=r0*r0 ∧
    (OSP.SquareGridUpper.sqlen v:ℝ)=r1*r1 ∧
    (OSP.SquareGridUpper.sqlen w:ℝ)=r2*r2 := by
  dsimp only
  rw [norm_mul,norm_mul,norm_mul]
  unfold R R2
  rw [rot_normsq (1/2) (root3/2) (by nlinarith [root3sq]),
      rot_normsq (-1/2) (root3/2) (by nlinarith [root3sq])]
  simp [OSP.SquareGridUpper.sqlen,normsq,dot,ivec]

theorem det_ids (u v w : OSP.SquareGridUpper.Plane) :
    (2*det (ivec u.x u.y) (R (ivec v.x v.y)) =
      OSP.SquareGridUpper.embed root3 (OSP.SquareGridUpper.rotDet u v)) ∧
    (2*det (R (ivec v.x v.y)) (R2 (ivec w.x w.y)) =
      OSP.SquareGridUpper.embed root3 (OSP.SquareGridUpper.rotDet v w)) ∧
    (2*det (R2 (ivec w.x w.y)) (ivec u.x u.y) =
      OSP.SquareGridUpper.embed root3 (OSP.SquareGridUpper.qneg (OSP.SquareGridUpper.rotDet w u))) := by
  obtain ⟨h0,h1,h2⟩ := OSP.SquareGridUpper.rotated_det_identification u v w root3 root3sq
  simp only [OSP.SquareGridUpper.planarDet, OSP.SquareGridUpper.baseVec,
    OSP.SquareGridUpper.twiceSixty, OSP.SquareGridUpper.twiceHundredTwenty] at h0 h1 h2
  simp only [R,R2,rot,ivec,det]
  exact ⟨by linarith only [h0],by linarith only [h1],by linarith only [h2]⟩

theorem real_mag (x : ℝ) : OSP.SquareGridUpper.mag x = |x| := by
  unfold OSP.SquareGridUpper.mag
  by_cases h : x<0
  · rw [if_pos h,abs_of_neg h]
  · rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]

theorem three_grid_real_upper (dir : ReducedDirichlet ℝ) (t0 t1 t2 x e : P) (L ε : ℝ)
    (he : normsq e=1) (hL : 0≤L) (hε : 0<ε) (hε1 : ε≤1)
    (m0 : Miss 1 0 t0 x e L ε) (m1 : Miss (1/2) (root3/2) t1 x e L ε)
    (m2 : Miss (-1/2) (root3/2) t2 x e L ε) :
    L*ε*ε<125 := by
  by_cases h : L*ε<8
  · exact OSP.SquareGridUpper.three_grid_short_segment L ε hε.le hε1 h
  have hh : 6≤L*ε := by linarith
  have hLL : 8≤L := by
    have e := mul_le_mul_of_nonneg_left hε1 hL
    linarith
  obtain ⟨p0,q0,h0⟩ := all_short dir 1 0 (by norm_num) t0 x e L ε he hL hε hε1 hh m0
  obtain ⟨p1,q1,h1⟩ := all_short dir (1/2) (root3/2) (by nlinarith [root3sq]) t1 x e L ε he hL hε hε1 hh m1
  obtain ⟨p2,q2,h2⟩ := all_short dir (-1/2) (root3/2) (by nlinarith [root3sq]) t2 x e L ε he hL hε hε1 hh m2
  let u : OSP.SquareGridUpper.Plane := ⟨p0,q0⟩
  let v : OSP.SquareGridUpper.Plane := ⟨p1,q1⟩
  let w : OSP.SquareGridUpper.Plane := ⟨p2,q2⟩
  let z0 := ivec p0 q0
  let z1 := R (ivec p1 q1)
  let z2 := R2 (ivec p2 q2)
  have idR : rot 1 0 (ivec p0 q0)=z0 := by simp [z0,ivec,rot]
  rw [idR] at h0
  change 1≤norm z1 ∧ norm z1≤3/ε ∧ -2≤L*dot z1 e ∧ L*dot z1 e≤2 at h1
  change 1≤norm z2 ∧ norm z2≤3/ε ∧ -2≤L*dot z2 e ∧ L*dot z2 e≤2 at h2
  obtain ⟨a0,a1,a2,a3⟩ := h0
  obtain ⟨b0,b1,b2,b3⟩ := h1
  obtain ⟨c0,c1,c2,c3⟩ := h2
  have ⟨n0,n1,n2⟩ := plane_norms u v w
  have ⟨i0,i1,i2⟩ := det_ids u v w
  have d0 := det_bound z0 z1 e L he hL a2 a3 b2 b3
  have d1 := det_bound z1 z2 e L he hL b2 b3 c2 c3
  have d2 := det_bound z2 z0 e L he hL c2 c3 a2 a3
  change 2*det z0 z1 = _ at i0
  change 2*det z1 z2 = _ at i1
  change 2*det z2 z0 = _ at i2
  rw [i0] at d0; rw [i1] at d1; rw [i2] at d2
  simp_rw [←real_mag] at d0 d1 d2
  exact OSP.SquareGridUpper.three_grid_upper_from_short_normals u v w root3 L (3/ε) ε
    (norm z0) (norm z1) (norm z2) root3sq root3pos.le hLL hε
    (by field_simp [hε.ne']) a0 b0 c0 a1 b1 c1 n0 n1 n2 d0 d1 d2
    (by intro k h; exact_mod_cast h) (by
      intro k h
      have hh : k<0 := by exact_mod_cast h
      have hk : (1:ℤ)≤-k := by omega
      exact_mod_cast hk)

def Margin (x : ℝ) : Prop := ∀ j : ℤ, (1/8:ℝ) ≤ |x-j|
theorem margin_interval (z : ℤ) (x : ℝ) (lo : (z:ℝ)+1/8≤x) (hi : x≤(z:ℝ)+7/8) : Margin x := by
  intro j
  by_cases h : j≤z
  · have hj : (j:ℝ)≤z := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hj : (z:ℝ)+1≤j := by exact_mod_cast (show z+1≤j by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem margin_neg (x : ℝ) (h : Margin x) : Margin (-x) := by
  intro j
  have hj := h (-j)
  rw [Int.cast_neg] at hj
  simpa [abs_sub_comm,neg_sub,add_comm] using hj

theorem choose_good_in_interval (a b : ℝ) (h : (1/4:ℝ)≤b-a) :
    ∃ x, a≤x ∧ x≤b ∧ Margin x := by
  by_cases ha : Margin a
  · exact ⟨a,le_refl _,by linarith,ha⟩
  · unfold Margin at ha
    push Not at ha
    obtain ⟨j,hj⟩ := ha
    obtain ⟨lo,hi⟩ := abs_lt.mp hj
    refine ⟨(j:ℝ)+1/8,by linarith,by linarith,?_⟩
    exact margin_interval j _ (le_refl _) (by linarith)

theorem two_margins_pos (a b : ℝ) (ha : 0<a) : ∃ t, Margin t ∧ Margin (a*t+b) := by
  by_cases hb : (1/3:ℝ)≤a
  · obtain ⟨x,hx0,hx1,hx⟩ := choose_good_in_interval (a/8+b) (a*7/8+b) (by linarith)
    let t := (x-b)/a
    have ht : a*t=x-b := by dsimp [t]; field_simp
    refine ⟨t,margin_interval 0 t ?_ ?_,?_⟩
    · norm_num; exact (le_div_iff₀ ha).2 (by linarith)
    · norm_num; exact (div_le_iff₀ ha).2 (by linarith)
    · rwa [ht,sub_add_cancel]
  · let q := ((1/8:ℝ)-b)/a-1/2
    let n : ℤ := ⌈q⌉
    let t : ℝ := n+1/2
    have lo := Int.le_ceil q
    have hi := Int.ceil_lt_add_one q
    change q≤(n:ℝ) at lo
    change (n:ℝ)<q+1 at hi
    have hq : a*(q+1/2)=1/8-b := by dsimp [q]; field_simp; ring
    have h0 : a*(q+1/2)≤a*t := mul_le_mul_of_nonneg_left (by dsimp [t]; linarith) ha.le
    have h1 : a*t<a*(q+1/2+1) := mul_lt_mul_of_pos_left (by dsimp [t]; linarith) ha
    refine ⟨t,margin_interval n t (by dsimp [t]; linarith) (by dsimp [t]; linarith),?_⟩
    refine margin_interval 0 _ ?_ ?_ <;> norm_num <;> nlinarith

theorem two_margins (a b : ℝ) (ha : a≠0) : ∃ t, Margin t ∧ Margin (a*t+b) := by
  by_cases hp : 0<a
  · exact two_margins_pos a b hp
  · obtain ⟨t,h0,h1⟩ := two_margins_pos (-a) b (by rcases lt_or_gt_of_ne ha with h|h <;> linarith)
    refine ⟨-t,margin_neg t h0,?_⟩
    simpa [mul_neg,neg_mul] using h1

theorem dot_add (a b c : P) : dot a (zadd b c)=dot a b + dot a c := by
  simp [dot,zadd]; ring
theorem dot_sub (a b c : P) : dot a (zsub b c)=dot a b - dot a c := by
  simp [dot,zsub]; ring
theorem dot_scl (a b : P) (r : ℝ) : dot a (scl r b)=r*dot a b := by
  simp [dot,scl]; ring

theorem three_start_phases (a b c t0 t1 t2 : P) (hab : det a b≠0) (hc : 0<normsq c) :
    ∃ x, Margin (dot a (zsub x t0)) ∧ Margin (dot b (zsub x t1)) ∧ Margin (dot c (zsub x t2)) := by
  let u : P := (b.2/det a b,-b.1/det a b)
  let v : P := (-a.2/det a b,a.1/det a b)
  have u0 : dot a u=1 := by simp [dot,u]; field_simp [hab]; unfold det; ring
  have u1 : dot b u=0 := by simp [dot,u]; field_simp [hab]; ring
  have v0 : dot a v=0 := by simp [dot,v]; field_simp [hab]; ring
  have v1 : dot b v=1 := by simp [dot,v]; field_simp [hab]; unfold det; ring
  let x0 := zadd (scl (dot a t0) u) (scl (dot b t1) v)
  have xA : dot a (zsub x0 t0)=0 := by
    simp [x0,dot_sub,dot_add,dot_scl,u0,v0]
  have xB : dot b (zsub x0 t1)=0 := by
    simp [x0,dot_sub,dot_add,dot_scl,u1,v1]
  have split_phase (z t : P) (q r : ℝ) :
      dot z (zsub (zadd x0 (zadd (scl q u) (scl r v))) t) =
      q*dot z u+r*dot z v+dot z (zsub x0 t) := by
    simp [dot_sub,dot_add,dot_scl]; ring
  have eh : Margin (1/2) := by simpa using (margin_interval 0 (1/2) (by norm_num) (by norm_num))
  by_cases hu : dot c u ≠ 0
  · obtain ⟨q,hq,hc⟩ := two_margins _ ((1/2)*dot c v+dot c (zsub x0 t2)) hu
    refine ⟨zadd x0 (zadd (scl q u) (scl (1/2) v)),?_,?_,?_⟩
    · simpa [split_phase,u0,v0,xA] using hq
    · simpa [split_phase,u1,v1,xB] using eh
    · rw [split_phase]
      convert hc using 1 <;> ring
  · have hv : dot c v≠0 := by
      intro hz
      have h0 : c.1*b.2-c.2*b.1=0 := by
        simp [dot,u] at hu
        field_simp [hab] at hu
        linarith
      have h1 : -(c.1*a.2)+c.2*a.1=0 := by
        simp [dot,v] at hz
        field_simp [hab] at hz
        linarith
      have hC1 : c.1*det a b=0 := by
        unfold det
        linear_combination a.1*h0+b.1*h1
      have hC2 : c.2*det a b=0 := by
        unfold det
        linear_combination a.2*h0+b.2*h1
      have e0 := (mul_eq_zero.mp hC1).resolve_right hab
      have e1 := (mul_eq_zero.mp hC2).resolve_right hab
      simp [normsq,dot,e0,e1] at hc
    obtain ⟨q,hq,hc⟩ := two_margins _ ((1/2)*dot c u+dot c (zsub x0 t2)) hv
    refine ⟨zadd x0 (zadd (scl (1/2) u) (scl q v)),?_,?_,?_⟩
    · simpa [split_phase,u0,v0,xA] using eh
    · simpa [split_phase,u1,v1,xB] using hq
    · rw [split_phase]
      convert hc using 1 <;> ring
theorem rot_dot (c s : ℝ) (h : c*c+s*s=1) (a b : P) :
    dot (rot c s a) (rot c s b) = dot a b := by
  simp [dot,rot]
  nlinarith [congrArg (fun l=>l*(a.1*b.1+a.2*b.2)) h]
theorem dot_comm (a b : P) : dot a b=dot b a := by simp [dot,mul_comm]

theorem centered_corridor (c s : ℝ) (hc : c*c+s*s=1) (p q : ℤ) (shift x e : P)
    (h ε margin : ℝ) (_hp : 0≤h) (he : 0≤ε)
    (hgap : ∀ j : ℤ, margin≤|dot (rot c s (ivec p q)) (zsub x shift) - j|)
    (hbudget : h*|dot (rot c s (ivec p q)) e| + ε*norm (rot c s (ivec p q)) < margin) :
    Miss c s shift (point x e (-h)) e (2*h) ε := by
  let z := rot c s (ivec p q)
  intro t ht hT m n
  by_contra! hNear
  let Y := point (point x e (-h)) e t
  let g := zadd shift (rot c s (ivec m n))
  let W := zsub Y g
  change normsq W≤ε*ε at hNear
  have hn : norm W≤ε := by nlinarith [norm_mul W,norm_nonneg W]
  let j : ℤ := p*m+q*n
  have integral : dot z (zsub g shift) = j := by
    have X : zsub g shift=rot c s (ivec m n) := by
      apply Prod.ext <;> simp [g,zadd,zsub]
    rw [X,rot_dot c s hc]
    simp [j,dot,ivec]
  have motion : point (point x e (-h)) e t = point x e (t-h) := by
    apply Prod.ext <;> simp [point,zadd,scl] <;> ring
  have eW : dot z W = dot z (zsub x shift)+ (t-h)*dot z e - j := by
    dsimp [W,Y]
    rw [motion]
    have eG := integral
    rw [dot_sub] at eG
    simp [dot_sub,point,dot_add,dot_scl]
    linarith
  have hd : |dot z W|≤norm z*ε :=
    (dot_det_bound z W).1.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg z))
  have htAbs : |t-h|≤h := abs_le.mpr ⟨by linarith,by linarith⟩
  have hErr : |(t-h)*dot z e|≤h*|dot z e| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right htAbs (abs_nonneg _)
  have hb := abs_sub (dot z W) ((t-h)*dot z e)
  have heq : dot z W - (t-h)*dot z e = dot z (zsub x shift)-j := by rw [eW]; ring
  rw [heq] at hb
  have hlow := hgap j
  change margin≤|dot z (zsub x shift)-(j:ℝ)| at hlow
  change h*|dot z e|+ε*norm z<margin at hbudget
  nlinarith

theorem square_int_norm (p q : ℤ) : normsq (ivec p q) = ((p*p+q*q:ℤ):ℝ) := by
  simp [normsq,dot,ivec]

theorem dot_perp (a : P) (ha : 0<norm a) :
    let e : P := (-a.2/norm a,a.1/norm a)
    normsq e=1 ∧ dot a e=0 ∧ ∀ z, dot z e=det a z/norm a := by
  have hN : norm a^2=normsq a := by rw [pow_two,norm_mul]
  dsimp only
  constructor
  · simp [normsq,dot] at hN ⊢
    field_simp [ha.ne']
    nlinarith only [hN]
  · constructor
    · simp [dot]; field_simp [ha.ne']; ring
    · intro z; simp [dot,det]; field_simp [ha.ne']; ring

theorem pell_den_real (k : ℕ) (hk : 0<k) (ε : ℝ) (he : 0<ε) (hle : (k:ℝ)*ε≤1) :
    ∃ n, let q : ℝ := (OSP.SquareGridPell.pell n).2
      (k:ℝ)*q*ε≤1 ∧ 1<(4*(k:ℝ))*q*ε := by
  let H := ⌊(1/ε:ℝ)⌋₊
  have hkH : k≤H := Nat.le_floor ((le_div_iff₀ he).mpr hle)
  obtain ⟨n,hlo,hhi⟩ := OSP.SquareGridPell.bracket_factor_four k H hk hkH
  have lo : (k:ℝ)*((OSP.SquareGridPell.pell n).2:ℝ)≤H := by exact_mod_cast hlo
  have hi : (1/ε:ℝ) < ((4*k)*(OSP.SquareGridPell.pell n).2:ℕ) := by
    exact (Nat.floor_lt (by positivity)).mp hhi
  refine ⟨n,(le_div_iff₀ he).mp (lo.trans (Nat.floor_le (by positivity))),?_⟩
  exact (div_lt_iff₀ he).mp (by push_cast at hi; nlinarith)
theorem pell_real (n : ℕ) :
    let p : ℝ := (OSP.SquareGridPell.pell n).1
    let q : ℝ := (OSP.SquareGridPell.pell n).2
    1≤q ∧ root3*q<p ∧ p≤2*q ∧
    (p-root3*q)*(p+root3*q)=1 := by
  have h := OSP.SquareGridPell.pell_wedge n
  have hI := OSP.SquareGridPell.pell_identity n
  let p : ℝ := (OSP.SquareGridPell.pell n).1
  let q : ℝ := (OSP.SquareGridPell.pell n).2
  change 1≤q ∧ root3*q<p ∧ p≤2*q ∧ (p-root3*q)*(p+root3*q)=1
  have hq : 1≤q := by dsimp [q]; exact_mod_cast (show 1≤(OSP.SquareGridPell.pell n).2 by omega)
  have hp : p≤2*q := by dsimp [p,q]; exact_mod_cast (show (OSP.SquareGridPell.pell n).1≤2*(OSP.SquareGridPell.pell n).2 by omega)
  have hpp : p^2=3*q^2+1 := by dsimp [p,q]; exact_mod_cast hI
  have e : (root3*q)^2=3*q^2 := by rw [mul_pow,pow_two root3,root3sq]
  have h0 : 0≤p := by dsimp [p]; positivity
  have h1 : root3*q<p := by
    by_contra! ee
    have hc := mul_self_le_mul_self h0 ee
    nlinarith
  refine ⟨hq,h1,hp,?_⟩
  nlinarith

theorem three_exact_geometry (n : ℕ) :
    let p : ℤ := (OSP.SquareGridPell.pell n).1
    let q : ℤ := (OSP.SquareGridPell.pell n).2
    let A : ℤ := 3*q-p
    let B : ℤ := 3*(p-q)
    let z0 := ivec (4*A) 2
    let zP := R (ivec A (2-B))
    let zM := R2 (ivec (-A) (-2-B))
    4*(q:ℝ) ≤ norm z0 ∧ norm z0 < 9*(q:ℝ) ∧ norm zP < 9*(q:ℝ) ∧ norm zM < 9*(q:ℝ) ∧
    det z0 zP ≠ 0 ∧ 0<normsq zM ∧
    |det z0 zP| < 5/(q:ℝ) ∧ |det z0 zM| < 5/(q:ℝ) := by
  dsimp only
  let p : ℝ := (OSP.SquareGridPell.pell n).1
  let q : ℝ := (OSP.SquareGridPell.pell n).2
  let s := root3
  let A := 3*q-p
  let B := 3*(p-q)
  let z0 : P := (4*A,2)
  let zP := R (A,2-B)
  let zM := R2 (-A,-2-B)
  have ⟨hq,hp0,hp1,htT⟩ := pell_real n
  change 1≤q at hq
  change s*q<p at hp0
  change p≤2*q at hp1
  change (p-s*q)*(p+s*q)=1 at htT
  let t := p-s*q
  let T := p+s*q
  have hs : s*s=3 := root3sq
  have hs0 : 0<s := root3pos
  have hs2 : s<2 := root3lt
  have hs1 : (3/2:ℝ)<s := by nlinarith
  have ht0 : 0<t := sub_pos.mpr hp0
  have hT : 3*q<T := by dsimp [T]; nlinarith
  have ht : t<1/3 := by
    have hb := mul_lt_mul_of_pos_left hT ht0
    change t*T=1 at htT
    rw [htT] at hb
    nlinarith [mul_le_mul_of_nonneg_left hq ht0.le]
  have hqt : q*t<1/3 := by
    have hb := mul_lt_mul_of_pos_left hT ht0
    change t*T=1 at htT
    rw [htT] at hb
    nlinarith
  have hA0 : q≤A := by dsimp [A]; linarith
  have hA1 : A≤3*q/2 := by dsimp [A]; nlinarith
  have hB0 : 0≤B := by dsimp [B]; nlinarith
  have hB1 : B≤3*q := by dsimp [B]; linarith
  have hM : zM = rot (1/2) (-s/2) (A,2+B) := by
    apply Prod.ext <;> simp [zM,R2,rot,s] <;> ring
  have de₁ : 3*A-s*B = -3*(1+s)*t := by
    dsimp [A,B,t]
    linear_combination -3*q*hs
  have de₂ : 2*s*A^2-2*A*B+2*s = (6+4*s)*t^2 := by
    have hi := OSP.SquareGridPell.pell_identity n
    have hP : p^2=3*q^2+1 := by dsimp [p,q]; exact_mod_cast hi
    dsimp [A,B,t]
    linear_combination (-2*s)*hP + (8*p*q-(6+4*s)*q^2)*hs
  have dP : det z0 zP = -3*(1+s)*t+(6+4*s)*t^2 := by
    rw [←de₁,←de₂]
    change 4*A*(s/2*A+(1/2)*(2-B))-2*((1/2)*A-s/2*(2-B)) = _
    ring
  have dM : det z0 zM = -3*(1+s)*t-(6+4*s)*t^2 := by
    rw [hM,←de₁,←de₂]
    change 4*A*((-s/2)*A+(1/2)*(2+B))-2*((1/2)*A-(-s/2)*(2+B)) = _
    ring
  have term (d : ℝ) (hd : d=-3*(1+s)*t+(6+4*s)*t^2 ∨ d=-3*(1+s)*t-(6+4*s)*t^2) :
      |d|<5/q := by
    have e0 : 3*(1+s)*t≤9*t := by nlinarith
    have e1 : (6+4*s)*t^2≤14*t^2 := by nlinarith
    have htq : 0<q := by linarith
    have H : q*(9*t+14*t^2)<5 := by
      have a := mul_lt_mul_of_pos_right hqt (show 0<(9:ℝ)+14*t by linarith)
      nlinarith
    have hD : |d|≤9*t+14*t^2 := by
      apply abs_le.mpr
      obtain he|he := hd <;> rw [he] <;> constructor <;>
        nlinarith [mul_nonneg (show 0≤6+4*s by linarith) (sq_nonneg t),
          mul_nonneg (show 0≤3*(1+s) by linarith) ht0.le]
    exact hD.trans_lt ((lt_div_iff₀ htq).2 (by nlinarith))
  have nd : det z0 zP≠0 := by
    rw [dP]
    have e : (6+4*s)*t < 3*(1+s) := by
      have hh := mul_lt_mul_of_pos_left ht (show 0<6+4*s by linarith)
      linarith
    nlinarith [mul_lt_mul_of_pos_right e ht0]
  have n0 := norm_mul z0
  have nP := norm_mul zP
  have nM := norm_mul zM
  change norm z0*norm z0 = 4*A*(4*A)+2*2 at n0
  have eR : (1/2:ℝ)*(1/2)+(s/2)*(s/2)=1 := by nlinarith
  have eR2 : (-1/2:ℝ)*(-1/2)+(s/2)*(s/2)=1 := by nlinarith
  change norm zP*norm zP = normsq (rot (1/2) (s/2) (A,2-B)) at nP
  rw [rot_normsq _ _ eR] at nP
  change norm zM*norm zM = normsq (rot (-1/2) (s/2) (-A,-2-B)) at nM
  rw [rot_normsq _ _ eR2] at nM
  change _ = A*A+(2-B)*(2-B) at nP
  change _ = (-A)*(-A)+(-2-B)*(-2-B) at nM
  have bound0 : 4*q≤norm z0 := by
    have hn := norm_nonneg z0
    by_contra! h
    nlinarith [mul_self_lt_mul_self hn h, mul_self_le_mul_self (show 0≤4*q by linarith) (show 4*q≤4*A by linarith)]
  have bound0' : norm z0<9*q := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (show 0≤9*q by linarith) h,
      mul_self_le_mul_self (show 0≤4*A by linarith) (show 4*A≤6*q by linarith), sq_nonneg (q-1)]
  have boundP : norm zP<9*q := by
    by_contra! h
    have B2 : (2-B)^2 ≤ (5*q)^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    nlinarith [mul_self_le_mul_self (show 0≤9*q by linarith) h,
      mul_self_le_mul_self (show 0≤A by linarith) hA1]
  have boundM : norm zM<9*q := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (show 0≤9*q by linarith) h,
      mul_self_le_mul_self (show 0≤A by linarith) hA1,
      mul_self_le_mul_self (show 0≤2+B by linarith) (show 2+B≤5*q by linarith)]
  have nzM : 0<normsq zM := by
    change 0<normsq (rot (-1/2) (s/2) (-A,-2-B))
    rw [rot_normsq _ _ eR2]
    simp [normsq,dot]
    nlinarith [sq_nonneg (A-1)]
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,ivec]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  exact ⟨bound0,bound0',boundP,boundM,nd,nzM,term _ (Or.inl dP),term _ (Or.inr dM)⟩
end
end OSP.SquareGridReal
