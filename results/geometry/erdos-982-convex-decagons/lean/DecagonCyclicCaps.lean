import Mathlib.Tactic

namespace OSP.Decagon

abbrev P := ℝ × ℝ
def addP (u v : P) : P := (u.1+v.1,u.2+v.2)
def subP (u v : P) : P := (u.1-v.1,u.2-v.2)
def scaleP (t : ℝ) (u : P) : P := (t*u.1,t*u.2)
def ip (u v : P) : ℝ := u.1*v.1+u.2*v.2
def area2 (u v : P) : ℝ := u.1*v.2-u.2*v.1
def q (u : P) : ℝ := ip u u
def dsq (u v : P) : ℝ := q (subP u v)

theorem circCapObtuse (a b x : P) (R : ℝ)
    (ha : q a=R) (hb : q b=R) (hx : q x≤R)
    (cap : q (addP a b)≤2*ip x (addP a b)) :
    ip (subP a x) (subP b x)≤0 := by
  unfold q ip addP subP at *
  nlinarith only [ha,hb,hx,cap]

theorem areaCoords (u v w : P) :
    scaleP (area2 u v) w =
      addP (scaleP (area2 w v) u) (scaleP (area2 u w) v) := by
  apply Prod.ext <;> simp only [scaleP,area2,addP] <;> ring

theorem obtuseForcesCone (u v a b : P)
    (_hdet : 0 < area2 u v)
    (hu : 0 < q u) (hv : 0 < q v)
    (ha1 : 0≤area2 a v) (ha2 : 0≤area2 u a)
    (hb1 : 0≤area2 b v) (hb2 : 0≤area2 u b)
    (ha : 0<area2 a v+area2 u a) (hb : 0<area2 b v+area2 u b)
    (hab : ip a b≤0) : ip u v≤0 := by
  by_contra! hp
  have hE : area2 u v * area2 u v * ip a b =
        (area2 a v * area2 b v)*q u +
        (area2 a v * area2 u b)*ip u v +
        (area2 u a * area2 b v)*ip u v +
        (area2 u a * area2 u b)*q v := by
    calc
      _ = ip (scaleP (area2 u v) a) (scaleP (area2 u v) b) := by simp [ip,scaleP]; ring
      _ = _ := by rw [areaCoords u v a,areaCoords u v b]; simp [ip,scaleP,addP,q]; ring
  have hL := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (area2 u v)) hab
  have hL' : area2 u v * area2 u v * ip a b ≤ 0 := by simpa [sq] using hL
  have hA : 0≤(area2 a v * area2 b v)*q u := mul_nonneg (mul_nonneg ha1 hb1) hu.le
  have hB : 0≤(area2 a v * area2 u b)*ip u v := mul_nonneg (mul_nonneg ha1 hb2) hp.le
  have hC : 0≤(area2 u a * area2 b v)*ip u v := mul_nonneg (mul_nonneg ha2 hb1) hp.le
  have hD : 0≤(area2 u a * area2 u b)*q v := mul_nonneg (mul_nonneg ha2 hb2) hv.le
  have aa := lt_or_eq_of_le ha1
  have bb := lt_or_eq_of_le hb1
  rcases aa with haa | haa <;> rcases bb with hbb | hbb
  · linarith only [hE,hL',hB,hC,hD,mul_pos (mul_pos haa hbb) hu]
  · have hb2' : 0<area2 u b := by linarith
    linarith only [hE,hL',hA,hC,hD,mul_pos (mul_pos haa hb2') hp]
  · have ha2' : 0<area2 u a := by linarith
    linarith only [hE,hL',hA,hB,hD,mul_pos (mul_pos ha2' hbb) hp]
  · have ha2' : 0<area2 u a := by linarith
    have hb2' : 0<area2 u b := by linarith
    linarith only [hE,hL',hA,hB,hC,mul_pos (mul_pos ha2' hb2') hv]

theorem obtuseStrictLonger (u x v : P) (h : ip (subP u x) (subP v x)≤0)
    (hu : 0<dsq u x) (hv : 0<dsq v x) :
    dsq u x<dsq u v ∧ dsq v x<dsq u v := by
  have hr : dsq u v = dsq u x + dsq v x - 2 * ip (subP u x) (subP v x) := by
    unfold dsq q ip subP
    ring
  constructor <;> linarith

#print axioms circCapObtuse
#print axioms obtuseForcesCone
#print axioms obtuseStrictLonger
end OSP.Decagon

namespace OSP.Decagon

def turn (a b x : P) : ℝ := area2 (subP b a) (subP x a)
def ccw (i j k : Fin 10) : Prop := (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
def cyclicConvex (p : Fin 10 → P) : Prop :=
  Function.Injective p ∧ ∀ i j k, ccw i j k → 0 < turn (p i) (p j) (p k)

def capGap (a x : Fin 10) : ℕ := (x.val+10-a.val)%10

theorem ccwOfGaps (a u v w : Fin 10)
    (h1 : capGap a u < capGap a v) (h2 : capGap a v < capGap a w) : ccw u v w := by
  have ha := a.isLt
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  unfold capGap at h1 h2
  unfold ccw
  change (u.val<v.val ∧ v.val<w.val) ∨ (v.val<w.val ∧ w.val<u.val) ∨ (w.val<u.val ∧ u.val<v.val)
  omega

theorem ccwCycle {u v w : Fin 10} (h : ccw u v w) : ccw v w u := by
  unfold ccw at *
  tauto

theorem turnSwap (a b c : P) : turn a b c = -turn a c b := by
  simp [turn,area2,subP]; ring

theorem sqDistPos {a b : P} (h : a≠b) : 0 < dsq a b := by
  by_contra! hn
  simp only [dsq,q,ip,subP] at hn
  have h1 : a.1-b.1=0 := by nlinarith [sq_nonneg (a.2-b.2)]
  have h2 : a.2-b.2=0 := by nlinarith [sq_nonneg (a.1-b.1)]
  exact h (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))

theorem diskChordOpposite (a b x : P) (R : ℝ)
    (ha : q a=R) (hb : q b=R) (hx : q x≤R) (hu : 0<q (subP b a))
    (hside : turn a b 0 * turn a b x ≤ 0) :
    ip (subP a x) (subP b x)≤0 := by
  apply circCapObtuse a b x R ha hb hx
  let u := subP b a
  let m := addP a b
  let w := subP x a
  have huo : ip m u=0 := by
    simp only [u,m,ip,subP,addP]
    unfold q ip at ha hb
    nlinarith only [ha,hb]
  have hcross : area2 u m = -2 * turn a b 0 := by
    simp [u,m,turn,area2,subP,addP]
    ring
  have hd : q u * ip m w =
      ip u m * ip u w + area2 u m * area2 u w := by
    unfold q ip area2
    ring
  have hsymm : ip u m=ip m u := by unfold ip; ring
  rw [hsymm,huo,hcross,zero_mul,zero_add,mul_assoc] at hd
  have hprod : 0≤(-2:ℝ) * (turn a b 0*area2 u w) :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) hside
  have hmw : 0 ≤ ip m w := by
    exact le_of_mul_le_mul_left (show q u * 0 ≤ q u * ip m w by rw [mul_zero,hd]; exact hprod) hu
  simp only [q,ip,addP,subP,m,w] at hmw ha hb ⊢
  nlinarith only [hmw,ha,hb]

theorem coeffPos (u v z : P) (hdet : 0 < area2 u v)
    (hz : 0 < q z) (h1 : 0 ≤ area2 z v) (h2 : 0 ≤ area2 u z) :
    0 < area2 z v + area2 u z := by
  by_contra! h
  have he1 : area2 z v=0 := by linarith
  have he2 : area2 u z=0 := by linarith
  have hh := areaCoords u v z
  rw [he1,he2] at hh
  have t1 := congrArg Prod.fst hh
  have t2 := congrArg Prod.snd hh
  simp only [addP,scaleP,zero_mul,add_zero] at t1 t2
  rcases mul_eq_zero.mp t1 with h | h
  · exact hdet.ne' h
  · rcases mul_eq_zero.mp t2 with h' | h'
    · exact hdet.ne' h'
    · simp [q,ip,h,h'] at hz

theorem gap_self (a : Fin 10) : capGap a a = 0 := by
  unfold capGap; omega

theorem capGeometry (p : Fin 10 → P) (hp : cyclicConvex p)
    (a b u x v : Fin 10) (R : ℝ)
    (ha : q (p a)=R) (hb : q (p b)=R) (hx : q (p x)≤R)
    (hc : 0 ≤ turn (p a) (p b) 0)
    (h1 : capGap a u < capGap a x) (h2 : capGap a x < capGap a v)
    (h3 : capGap a v ≤ capGap a b) :
    dsq (p u) (p x) < dsq (p u) (p v) ∧ dsq (p v) (p x) < dsq (p u) (p v) := by
  have ha0 : 0<capGap a x := Nat.zero_le _ |>.trans_lt h1
  have hav : 0<capGap a v := ha0.trans h2
  have hab : 0<capGap a b := hav.trans_le h3
  have hxb : capGap a x < capGap a b := h2.trans_le h3
  have hnab : b≠a := by intro h; subst b; rw [gap_self] at hab; omega
  have hnxa : a≠x := by intro h; subst x; rw [gap_self] at ha0; omega
  have hnxb : b≠x := by intro h; subst b; exact (lt_irrefl _) hxb
  have hnxu : u≠x := by intro h; subst u; exact (lt_irrefl _) h1
  have hnxv : v≠x := by intro h; subst v; exact (lt_irrefl _) h2
  have hp' : ∀ i j, i≠j → 0<dsq (p i) (p j) :=
    fun i j hij => sqDistPos (fun e => hij (hp.1 e))
  have htx : turn (p a) (p b) (p x) < 0 := by
    rw [turnSwap]
    exact neg_neg_of_pos (hp.2 a x b (ccwOfGaps a a x b (by rwa [gap_self]) hxb))
  have hbase := diskChordOpposite (p a) (p b) (p x) R ha hb hx (hp' b a hnab)
    (mul_nonpos_of_nonneg_of_nonpos hc htx.le)
  have hdet := hp.2 x v u (ccwCycle (ccwOfGaps a u x v h1 h2))
  have hA : 0 ≤ turn (p x) (p a) (p u) := by
    by_cases ee : u=a
    · subst u; simp [turn,area2,mul_comm]
    · have hgu : 0 < capGap a u := by
        unfold capGap; have ha8 := a.isLt; have hu8 := u.isLt
        have hne : u.val ≠ a.val := fun h => ee (Fin.ext h)
        omega
      exact (hp.2 x a u (ccwCycle (ccwCycle (ccwOfGaps a a u x (by rwa [gap_self]) h1)))).le
  have hB : 0 ≤ turn (p x) (p v) (p a) :=
    (hp.2 x v a (ccwCycle (ccwOfGaps a a x v (by rwa [gap_self]) h2))).le
  have hC : 0 ≤ turn (p x) (p b) (p u) :=
    (hp.2 x b u (ccwCycle (ccwOfGaps a u x b h1 hxb))).le
  have hD : 0 ≤ turn (p x) (p v) (p b) := by
    by_cases ee : v=b
    · subst v; simp [turn,area2,mul_comm]
    · have hev : capGap a v < capGap a b := by
        apply lt_of_le_of_ne h3
        intro h
        unfold capGap at h
        have ha8 := a.isLt; have hv8 := v.isLt; have hb8 := b.isLt
        exact ee (Fin.ext (by omega))
      exact (hp.2 x v b (ccwOfGaps a x v b h2 hev)).le
  have hs := obtuseForcesCone (subP (p v) (p x)) (subP (p u) (p x))
    (subP (p a) (p x)) (subP (p b) (p x)) hdet (hp' v x hnxv) (hp' u x hnxu)
    hA hB hC hD
    (coeffPos _ _ _ hdet (hp' a x hnxa) hA hB)
    (coeffPos _ _ _ hdet (hp' b x hnxb) hC hD) hbase
  have hs' : ip (subP (p u) (p x)) (subP (p v) (p x)) ≤ 0 := by
    convert hs using 1 <;> simp only [ip] <;> ring
  exact obtuseStrictLonger (p u) (p x) (p v) hs' (hp' u x hnxu) (hp' v x hnxv)

/-- For three support contacts, the center is in the left half-plane of
each of the three counterclockwise support chords. -/
theorem supportHullSide (a b d o : P) (ht : 0≤turn a b d)
    (ho : o ∈ convexHull ℝ ({a,b,d} : Set P)) :
    0≤turn a b o := by
  let S : Set P := {x | 0≤turn a b x}
  have hS : Convex ℝ S := by
    intro x hx y hy r t hr ht ht1
    change 0 ≤ turn a b x at hx
    change 0 ≤ turn a b y at hy
    change 0 ≤ turn a b (r*x.1+t*y.1,r*x.2+t*y.2)
    have hlin : turn a b (r*x.1+t*y.1,r*x.2+t*y.2)
         = r*turn a b x + t*turn a b y := by
      simp only [turn,area2,subP]
      linear_combination (((b.1-a.1)*a.2-(b.2-a.2)*a.1)) * ht1
    rw [hlin]
    exact add_nonneg (mul_nonneg hr hx) (mul_nonneg ht hy)
  have hsub : ({a,b,d} : Set P) ⊆ S := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    change 0 ≤ turn a b x
    rcases hx with e | e | e
    · rw [e]; simp [turn,area2,subP]
    · rw [e]; simp [turn,area2,subP,mul_comm]
    · rwa [e]
  exact convexHull_min hsub hS ho

def advance (a : Fin 10) (k : ℕ) : Fin 10 := Fin.ofNat 10 (a.val+k)

theorem gap_advance (a : Fin 10) {k : ℕ} (hk : k<10) :
    capGap a (advance a k) = k := by
  have ha := a.isLt
  change (((a.val+k)%10)+10-a.val)%10 = k
  omega

def SmallSquaredPins (p : Fin 10 → P) : Prop :=
  ∀ pin a b c d e : Fin 10, a≠pin → b≠pin → c≠pin → d≠pin → e≠pin →
    dsq (p pin) (p a) = dsq (p pin) (p b) ∨
    dsq (p pin) (p a) = dsq (p pin) (p c) ∨
    dsq (p pin) (p a) = dsq (p pin) (p d) ∨
    dsq (p pin) (p a) = dsq (p pin) (p e) ∨
    dsq (p pin) (p b) = dsq (p pin) (p c) ∨
    dsq (p pin) (p b) = dsq (p pin) (p d) ∨
    dsq (p pin) (p b) = dsq (p pin) (p e) ∨
    dsq (p pin) (p c) = dsq (p pin) (p d) ∨
    dsq (p pin) (p c) = dsq (p pin) (p e) ∨
    dsq (p pin) (p d) = dsq (p pin) (p e)

theorem convexCapGapLeFour (p : Fin 10 → P) (hp : cyclicConvex p)
    (hsmall : SmallSquaredPins p) (a b : Fin 10) (R : ℝ)
    (ha : q (p a)=R) (hb : q (p b)=R) (hball : ∀ i, q (p i)≤R)
    (hc : 0 ≤ turn (p a) (p b) 0) :
    capGap a b≤4 := by
  by_contra! h
  have key (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j ≤ 5) :
      dsq (p a) (p (advance a i)) < dsq (p a) (p (advance a j)) := by
    apply (capGeometry p hp a b a (advance a i) (advance a j) R ha hb (hball _) hc ?_ ?_ ?_).1
    · rw [gap_self,gap_advance a (by omega)]; exact hi
    · rw [gap_advance a (by omega),gap_advance a (by omega)]; exact hij
    · rw [gap_advance a (by omega)]; omega
  have diff (i : ℕ) (hi : 0 < i) (hi' : i ≤ 5) : advance a i ≠ a := by
    intro he
    have h' := gap_advance a (k:=i) (by omega)
    rw [he,gap_self] at h'
    omega
  have hh := hsmall a (advance a 1) (advance a 2) (advance a 3) (advance a 4) (advance a 5)
      (diff 1 (by decide) (by decide)) (diff 2 (by decide) (by decide)) (diff 3 (by decide) (by decide)) (diff 4 (by decide) (by decide)) (diff 5 (by decide) (by decide))
  rcases hh with h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  · exact (ne_of_lt (key 1 2 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 1 3 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 1 4 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 1 5 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 2 3 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 2 4 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 2 5 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 3 4 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 3 5 (by decide) (by decide) (by decide))) h'
  · exact (ne_of_lt (key 4 5 (by decide) (by decide) (by decide))) h'

#print axioms capGeometry
#print axioms supportHullSide
#print axioms convexCapGapLeFour
end OSP.Decagon


namespace OSP.Decagon

/-- Reindex the contacts cyclically, placing a 4-edge gap first. -/
theorem rotateThreeCaps :
    ∀ a b c : Fin 10, a < b → b < c →
      b.val-a.val ≤ 4 → c.val-b.val ≤ 4 → 10+a.val-c.val ≤ 4 →
        ∃ k : Fin 10, ∃ t : Bool, ({a,b,c} : Finset (Fin 10)) = {k,k+4,k+(if t then 8 else 7)} := by
  decide

theorem twoCapsNeverCover :
    ∀ a b : Fin 10, a < b →
      ¬(b.val-a.val ≤ 4 ∧ 10+a.val-b.val ≤ 4) := by
  decide

#print axioms rotateThreeCaps
#print axioms twoCapsNeverCover
end OSP.Decagon

namespace OSP.Decagon

theorem gap_forward {a b : Fin 10} (h : a < b) : capGap a b = b.val-a.val := by
  have ha := a.isLt
  have hb := b.isLt
  change a.val < b.val at h
  unfold capGap
  omega

theorem gap_backward {a b : Fin 10} (h : a < b) : capGap b a = 10+a.val-b.val := by
  have ha := a.isLt
  have hb := b.isLt
  change a.val < b.val at h
  unfold capGap
  omega

theorem pairSupportImpossible (p : Fin 10 → P) (hp : cyclicConvex p)
    (hs : SmallSquaredPins p) (R : ℝ) (ball : ∀ i, q (p i) ≤ R)
    (a b : Fin 10) (hab : a < b) (ha : q (p a)=R) (hb : q (p b)=R)
    (hm : addP (p a) (p b)=0) : False := by
  have hO : turn (p a) (p b) 0 = 0 ∧ turn (p b) (p a) 0 = 0 := by
    have ha1 := congrArg Prod.fst hm
    have ha2 := congrArg Prod.snd hm
    simp only [addP,Prod.fst_zero,Prod.snd_zero] at ha1 ha2
    have ha1' : (p b).1 = -(p a).1 := by linarith
    have ha2' : (p b).2 = -(p a).2 := by linarith
    constructor <;> simp only [turn,area2,subP,Prod.fst_zero,Prod.snd_zero,ha1',ha2'] <;> ring
  have h1 := convexCapGapLeFour p hp hs a b R ha hb ball hO.1.ge
  have h2 := convexCapGapLeFour p hp hs b a R hb ha ball hO.2.ge
  rw [gap_forward hab] at h1
  rw [gap_backward hab] at h2
  exact twoCapsNeverCover a b hab ⟨h1,h2⟩

theorem tripleSupportRotates (p : Fin 10 → P) (hp : cyclicConvex p)
    (hs : SmallSquaredPins p) (R : ℝ) (ball : ∀ i, q (p i) ≤ R)
    (a b c : Fin 10) (hab : a < b) (hbc : b < c)
    (ha : q (p a)=R) (hb : q (p b)=R) (hc : q (p c)=R)
    (cent : (0:P) ∈ convexHull ℝ ({p a,p b,p c} : Set P)) :
    ∃ k : Fin 10, ∃ t : Bool, ({a,b,c} : Finset (Fin 10)) = {k,k+4,k+(if t then 8 else 7)} := by
  have hccw : ccw a b c := Or.inl ⟨hab,hbc⟩
  have hAB := supportHullSide (p a) (p b) (p c) 0 (hp.2 a b c hccw).le cent
  have hBC := supportHullSide (p b) (p c) (p a) 0 (hp.2 b c a (ccwCycle hccw)).le
    (by simpa only [Set.insert_comm (p a), Set.insert_comm (p b), Set.pair_comm] using cent)
  have hCA := supportHullSide (p c) (p a) (p b) 0 (hp.2 c a b (ccwCycle (ccwCycle hccw))).le
    (by simpa only [Set.insert_comm (p a), Set.insert_comm (p b), Set.pair_comm] using cent)
  have h1 := convexCapGapLeFour p hp hs a b R ha hb ball hAB
  have h2 := convexCapGapLeFour p hp hs b c R hb hc ball hBC
  have h3 := convexCapGapLeFour p hp hs c a R hc ha ball hCA
  rw [gap_forward hab] at h1
  rw [gap_forward hbc] at h2
  rw [gap_backward (hab.trans hbc)] at h3
  exact rotateThreeCaps a b c hab hbc h1 h2 h3

#print axioms pairSupportImpossible
#print axioms tripleSupportRotates
end OSP.Decagon
