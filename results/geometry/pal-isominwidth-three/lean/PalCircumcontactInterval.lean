import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace OSP.PalCircumcontact
open scoped BigOperators
noncomputable section

def grid : ℤ := 10^18
structure BoxVal where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr
def Covers (I : BoxVal) (x : ℝ) : Prop :=
  (I.lo:ℝ) ≤ (grid:ℝ)*x ∧ (grid:ℝ)*x ≤ I.hi

theorem grid_pos : 0 < (grid:ℝ) := by norm_num [grid]

def add (a b : BoxVal) : BoxVal := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : BoxVal) : BoxVal := ⟨a.lo-b.hi,a.hi-b.lo⟩
def maxB (a b : BoxVal) : BoxVal := ⟨max a.lo b.lo,max a.hi b.hi⟩
def minB (a b : BoxVal) : BoxVal := ⟨min a.lo b.lo,min a.hi b.hi⟩
def gridPoint (x : ℤ) : BoxVal := ⟨x,x⟩
def max0 (a : BoxVal) : BoxVal := maxB (gridPoint 0) a

theorem covers_add {a b : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (add a b) (x+y) := by
  rcases ha with ⟨h₁,h₂⟩
  rcases hb with ⟨h₃,h₄⟩
  unfold Covers add
  push_cast
  constructor <;> linarith only [h₁,h₂,h₃,h₄,show (grid:ℝ)*(x+y)=(grid:ℝ)*x+(grid:ℝ)*y by ring]

theorem covers_sub {a b : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (sub a b) (x-y) := by
  rcases ha with ⟨h₁,h₂⟩
  rcases hb with ⟨h₃,h₄⟩
  unfold Covers sub
  push_cast
  constructor <;> linarith only [h₁,h₂,h₃,h₄,show (grid:ℝ)*(x-y)=(grid:ℝ)*x-(grid:ℝ)*y by ring]

theorem covers_max {a b : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (maxB a b) (max x y) := by
  rcases ha with ⟨h₁,h₂⟩
  rcases hb with ⟨h₃,h₄⟩
  unfold Covers maxB
  rw [Int.cast_max,Int.cast_max, mul_max_of_nonneg _ _ grid_pos.le]
  exact ⟨max_le_max h₁ h₃,max_le_max h₂ h₄⟩

theorem covers_min {a b : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) :
    Covers (minB a b) (min x y) := by
  rcases ha with ⟨h₁,h₂⟩
  rcases hb with ⟨h₃,h₄⟩
  unfold Covers minB
  rw [Int.cast_min,Int.cast_min, mul_min_of_nonneg _ _ grid_pos.le]
  exact ⟨min_le_min h₁ h₃,min_le_min h₂ h₄⟩

theorem covers_gridPoint (x : ℤ) : Covers (gridPoint x) ((x:ℝ)/(grid:ℝ)) := by
  unfold Covers gridPoint
  rw [mul_div_assoc',mul_div_cancel_left₀ _ grid_pos.ne']
  constructor <;> rfl

theorem covers_max0 {a : BoxVal} {x : ℝ} (h : Covers a x) : Covers (max0 a) (max 0 x) := by
  have hz : Covers (gridPoint 0) 0 := by simpa using covers_gridPoint 0
  exact covers_max hz h

def RatTest (a : BoxVal) (n d : ℤ) : Prop :=
  0 < d ∧ a.lo*d ≤ grid*n ∧ grid*n ≤ a.hi*d
instance (a : BoxVal) (n d : ℤ) : Decidable (RatTest a n d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem covers_rat {a : BoxVal} {n d : ℤ} (h : RatTest a n d) : Covers a ((n:ℝ)/(d:ℝ)) := by
  rcases h with ⟨hd,h₁,h₂⟩
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  unfold Covers
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hd').2 (by exact_mod_cast h₁),(div_le_iff₀ hd').2 (by exact_mod_cast h₂)⟩

def sqrtTest (a o : BoxVal) : Prop :=
  0 ≤ a.lo ∧ 0 ≤ o.lo ∧ 0 ≤ o.hi ∧ o.lo^2 ≤ grid*a.lo ∧ grid*a.hi ≤ o.hi^2
instance (a o : BoxVal) : Decidable (sqrtTest a o) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem covers_sqrt {a o : BoxVal} {x : ℝ} (ha : Covers a x) (h : sqrtTest a o) :
    Covers o (Real.sqrt x) := by
  obtain ⟨hxa,hax⟩ := ha
  obtain ⟨ha,hL,hR,hL2,hR2⟩ := h
  have h₁ : (0:ℝ) ≤ a.lo := by exact_mod_cast ha
  have hx : 0≤x := nonneg_of_mul_nonneg_right (h₁.trans hxa) grid_pos
  have hu : (0:ℝ) ≤ o.lo := by exact_mod_cast hL
  have hv : (0:ℝ) ≤ o.hi := by exact_mod_cast hR
  have hz : 0≤(grid:ℝ)*Real.sqrt x := mul_nonneg grid_pos.le (Real.sqrt_nonneg _)
  unfold Covers
  constructor
  · apply (sq_le_sq₀ hu hz).mp
    rw [mul_pow,Real.sq_sqrt hx]
    calc
      _ ≤ (grid:ℝ)*a.lo := by exact_mod_cast hL2
      _ ≤ _ := by simpa [pow_two,mul_assoc] using mul_le_mul_of_nonneg_left hxa grid_pos.le
  · apply (sq_le_sq₀ hz hv).mp
    rw [mul_pow,Real.sq_sqrt hx]
    calc
      _ ≤ (grid:ℝ)*a.hi := by simpa [pow_two,mul_assoc] using mul_le_mul_of_nonneg_left hax grid_pos.le
      _ ≤ _ := by exact_mod_cast hR2

#print axioms covers_sqrt
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section

def mulTest (a b o : BoxVal) : Prop :=
  (o.lo*grid≤a.lo*b.lo ∧ o.lo*grid≤a.lo*b.hi ∧ o.lo*grid≤a.hi*b.lo ∧ o.lo*grid≤a.hi*b.hi) ∧
  (a.lo*b.lo≤o.hi*grid ∧ a.lo*b.hi≤o.hi*grid ∧ a.hi*b.lo≤o.hi*grid ∧ a.hi*b.hi≤o.hi*grid)
instance (a b o : BoxVal) : Decidable (mulTest a b o) := inferInstanceAs (Decidable (_ ∧ _))

theorem endpoint_min_mul {p q a b c d z : ℝ} (hpa : a≤p) (hpb : p≤b) (hqc : c≤q) (hqd : q≤d)
    (h₁ : z≤a*c) (h₂ : z≤a*d) (h₃ : z≤b*c) (h₄ : z≤b*d) : z≤p*q := by
  have hA : z≤a*q := by
    by_cases h : 0≤a
    · exact h₁.trans (mul_le_mul_of_nonneg_left hqc h)
    · exact h₂.trans (mul_le_mul_of_nonpos_left hqd (le_of_not_ge h))
  have hB : z≤b*q := by
    by_cases h : 0≤b
    · exact h₃.trans (mul_le_mul_of_nonneg_left hqc h)
    · exact h₄.trans (mul_le_mul_of_nonpos_left hqd (le_of_not_ge h))
  by_cases h : 0≤q
  · exact hA.trans (mul_le_mul_of_nonneg_right hpa h)
  · exact hB.trans (mul_le_mul_of_nonpos_right hpb (le_of_not_ge h))

theorem endpoint_max_mul {p q a b c d z : ℝ} (hpa : a≤p) (hpb : p≤b) (hqc : c≤q) (hqd : q≤d)
    (h₁ : a*c≤z) (h₂ : a*d≤z) (h₃ : b*c≤z) (h₄ : b*d≤z) : p*q≤z := by
  have hA : a*q≤z := by
    by_cases h : 0≤a
    · exact (mul_le_mul_of_nonneg_left hqd h).trans h₂
    · exact (mul_le_mul_of_nonpos_left hqc (le_of_not_ge h)).trans h₁
  have hB : b*q≤z := by
    by_cases h : 0≤b
    · exact (mul_le_mul_of_nonneg_left hqd h).trans h₄
    · exact (mul_le_mul_of_nonpos_left hqc (le_of_not_ge h)).trans h₃
  by_cases h : 0≤q
  · exact (mul_le_mul_of_nonneg_right hpb h).trans hB
  · exact (mul_le_mul_of_nonpos_right hpa (le_of_not_ge h)).trans hA

theorem covers_mul {a b o : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) (h : mulTest a b o) :
    Covers o (x*y) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩⟩ := h
  have hL : (o.lo:ℝ)*(grid:ℝ) ≤ ((grid:ℝ)*x)*((grid:ℝ)*y) := endpoint_min_mul ha.1 ha.2 hb.1 hb.2
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)
  have hR : ((grid:ℝ)*x)*((grid:ℝ)*y) ≤ (o.hi:ℝ)*(grid:ℝ) := endpoint_max_mul ha.1 ha.2 hb.1 hb.2
    (by exact_mod_cast h₅) (by exact_mod_cast h₆) (by exact_mod_cast h₇) (by exact_mod_cast h₈)
  unfold Covers
  have he : ((grid:ℝ)*x)*((grid:ℝ)*y)=((grid:ℝ)*(x*y))*(grid:ℝ) := by ring
  rw [he] at hL hR
  exact ⟨le_of_mul_le_mul_right hL grid_pos,le_of_mul_le_mul_right hR grid_pos⟩

def divTest (a b o : BoxVal) : Prop :=
  0<b.lo ∧ (o.lo*b.lo≤a.lo*grid ∧ o.lo*b.hi≤a.lo*grid) ∧
  (a.hi*grid≤o.hi*b.lo ∧ a.hi*grid≤o.hi*b.hi)
instance (a b o : BoxVal) : Decidable (divTest a b o) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem covers_div {a b o : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y) (h : divTest a b o) :
    Covers o (x/y) := by
  obtain ⟨h0,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  have hy : 0<y := pos_of_mul_pos_right ((show (0:ℝ)<b.lo by exact_mod_cast h0).trans_le hb.1) grid_pos.le
  have hL : (o.lo:ℝ)*((grid:ℝ)*y) ≤ (a.lo:ℝ)*(grid:ℝ) := by
    by_cases ho : 0≤(o.lo:ℝ)
    · exact (mul_le_mul_of_nonneg_left hb.2 ho).trans (by exact_mod_cast h₂)
    · exact (mul_le_mul_of_nonpos_left hb.1 (le_of_not_ge ho)).trans (by exact_mod_cast h₁)
  have hR : (a.hi:ℝ)*(grid:ℝ) ≤ (o.hi:ℝ)*((grid:ℝ)*y) := by
    by_cases ho : 0≤(o.hi:ℝ)
    · exact (show (a.hi:ℝ)*grid≤o.hi*(b.lo:ℝ) by exact_mod_cast h₃).trans (mul_le_mul_of_nonneg_left hb.1 ho)
    · exact (show (a.hi:ℝ)*grid≤o.hi*(b.hi:ℝ) by exact_mod_cast h₄).trans (mul_le_mul_of_nonpos_left hb.2 (le_of_not_ge ho))
  have hh₁ := hL.trans (mul_le_mul_of_nonneg_right ha.1 grid_pos.le)
  have hh₂ := (mul_le_mul_of_nonneg_right ha.2 grid_pos.le).trans hR
  unfold Covers
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hy).2
    apply le_of_mul_le_mul_right _ grid_pos
    simpa only [mul_assoc,mul_comm y (grid:ℝ)] using hh₁
  · apply (div_le_iff₀ hy).2
    apply le_of_mul_le_mul_right _ grid_pos
    simpa only [mul_assoc,mul_comm y (grid:ℝ)] using hh₂

#print axioms covers_mul
#print axioms covers_div
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section

def scaleTest (a : BoxVal) (n d : ℤ) (o : BoxVal) : Prop :=
  0≤n ∧ 0<d ∧ o.lo*d≤a.lo*n ∧ a.hi*n≤o.hi*d
instance (a : BoxVal) (n d : ℤ) (o : BoxVal) : Decidable (scaleTest a n d o) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem covers_scale {a o : BoxVal} {n d : ℤ} {x : ℝ} (ha : Covers a x) (h : scaleTest a n d o) :
    Covers o (((n:ℝ)/(d:ℝ))*x) := by
  obtain ⟨hn,hd,hL,hR⟩ := h
  have hnd : (0:ℝ)≤n := by exact_mod_cast hn
  have hdd : (0:ℝ)<d := by exact_mod_cast hd
  have hh₁ : (o.lo:ℝ)*(d:ℝ)≤((grid:ℝ)*x)*n :=
    (show (o.lo:ℝ)*(d:ℝ)≤a.lo*(n:ℝ) by exact_mod_cast hL).trans (mul_le_mul_of_nonneg_right ha.1 hnd)
  have hh₂ : ((grid:ℝ)*x)*n≤(o.hi:ℝ)*(d:ℝ) :=
    (mul_le_mul_of_nonneg_right ha.2 hnd).trans (by exact_mod_cast hR)
  unfold Covers
  have he : (grid:ℝ)*(((n:ℝ)/(d:ℝ))*x) = (((grid:ℝ)*x)*n)/d := by ring
  rw [he]
  exact ⟨(le_div_iff₀ hdd).2 hh₁,(div_le_iff₀ hdd).2 hh₂⟩

def absHi (a : BoxVal) : ℤ := max |a.lo| |a.hi|
def absLo (a : BoxVal) : ℤ := max 0 (max a.lo (-a.hi))
def sqTest (a o : BoxVal) : Prop :=
  o.lo*grid≤(absLo a)^2 ∧ (absHi a)^2≤o.hi*grid
instance (a o : BoxVal) : Decidable (sqTest a o) := inferInstanceAs (Decidable (_ ∧ _))

theorem covers_sq {a o : BoxVal} {x : ℝ} (ha : Covers a x) (h : sqTest a o) :
    Covers o (x^2) := by
  have hL : (absLo a:ℝ) ≤ |(grid:ℝ)*x| := by
    suffices (max (0:ℝ) (max (a.lo:ℝ) (-(a.hi:ℝ)))) ≤ |(grid:ℝ)*x| by exact_mod_cast this
    exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
      ((neg_le_neg ha.2).trans (neg_le_abs _)))
  have hR : |(grid:ℝ)*x| ≤ (absHi a:ℝ) := by
    suffices |(grid:ℝ)*x| ≤ (max |(a.lo:ℝ)| |(a.hi:ℝ)|) by exact_mod_cast this
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans ha.1),
      ha.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hLo : (0:ℝ) ≤ absLo a := by exact_mod_cast le_max_left (0:ℤ) (max a.lo (-a.hi))
  have hmax := pow_le_pow_left₀ (abs_nonneg _) hR 2
  have hmin := pow_le_pow_left₀ hLo hL 2
  rw [sq_abs,mul_pow] at hmax hmin
  obtain ⟨h₁,h₂⟩ := h
  have hL₂ := (show (o.lo:ℝ)*grid ≤ ((absLo a:ℤ):ℝ)^2 by exact_mod_cast h₁).trans hmin
  have hR₂ := hmax.trans (show ((absHi a:ℤ):ℝ)^2 ≤ (o.hi:ℝ)*grid by exact_mod_cast h₂)
  have he : (grid:ℝ)^2*x^2=((grid:ℝ)*x^2)*(grid:ℝ) := by ring
  rw [he] at hL₂ hR₂
  exact ⟨le_of_mul_le_mul_right hL₂ grid_pos,le_of_mul_le_mul_right hR₂ grid_pos⟩

theorem compare_boxes {a b : BoxVal} {x y : ℝ} (ha : Covers a x) (hb : Covers b y)
    (hab : b.hi < a.lo) : y < x := by
  apply lt_of_mul_lt_mul_left _ grid_pos.le
  exact hb.2.trans_lt ((show (b.hi:ℝ)<a.lo by exact_mod_cast hab).trans_le ha.1)

#print axioms covers_scale
#print axioms covers_sq
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section

def upDiv (x y : ℤ) : ℤ := - ((-x)/y)
def rationalBox (n d : ℤ) : BoxVal := ⟨grid*n/d,upDiv (grid*n) d⟩
def scaleBox (a : BoxVal) (n d : ℤ) : BoxVal := ⟨a.lo*n/d,upDiv (a.hi*n) d⟩
def sqrtBox (a : BoxVal) : BoxVal :=
  let l := Int.ofNat (Nat.sqrt ((grid*a.lo).toNat))
  let h := Int.ofNat (Nat.sqrt ((grid*a.hi).toNat))
  ⟨l,if h*h=grid*a.hi then h else h+1⟩
def sqBox (a : BoxVal) : BoxVal :=
  ⟨(absLo a)^2/grid,upDiv ((absHi a)^2) grid⟩
def mulBox (a b : BoxVal) : BoxVal :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s)/grid,upDiv (max (max p q) (max r s)) grid⟩
def divBox (a b : BoxVal) : BoxVal :=
  ⟨min (min (a.lo*grid/b.lo) (a.lo*grid/b.hi)) (min (a.hi*grid/b.lo) (a.hi*grid/b.hi)),
    max (max (upDiv (a.lo*grid) b.lo) (upDiv (a.lo*grid) b.hi)) (max (upDiv (a.hi*grid) b.lo) (upDiv (a.hi*grid) b.hi))⟩

inductive Expr where
  | var (k : ℕ)
  | rat (n d : ℤ)
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | times : Expr → Expr → Expr
  | quot : Expr → Expr → Expr
  | loMin : Expr → Expr → Expr
  | hiMax : Expr → Expr → Expr
  | square : Expr → Expr
  | root : Expr → Expr
  | positive : Expr → Expr
  | scale (n d : ℤ) (e : Expr)

def evalReal (v : ℕ → ℝ) : Expr → ℝ
  | .var k => v k
  | .rat n d => (n:ℝ)/(d:ℝ)
  | .plus a b => evalReal v a+evalReal v b
  | .minus a b => evalReal v a-evalReal v b
  | .times a b => evalReal v a*evalReal v b
  | .quot a b => evalReal v a/evalReal v b
  | .loMin a b => min (evalReal v a) (evalReal v b)
  | .hiMax a b => max (evalReal v a) (evalReal v b)
  | .square a => (evalReal v a)^2
  | .root a => Real.sqrt (evalReal v a)
  | .positive a => max 0 (evalReal v a)
  | .scale n d a => ((n:ℝ)/(d:ℝ))*evalReal v a

def evalBox (v : ℕ → BoxVal) : Expr → Option BoxVal
  | .var k => some (v k)
  | .rat n d => let o := rationalBox n d; if RatTest o n d then some o else none
  | .plus a b => do return add (← evalBox v a) (← evalBox v b)
  | .minus a b => do return sub (← evalBox v a) (← evalBox v b)
  | .times a b => do
    let aa ← evalBox v a
    let bb ← evalBox v b
    let o := mulBox aa bb
    if mulTest aa bb o then some o else none
  | .quot a b => do
    let aa ← evalBox v a
    let bb ← evalBox v b
    let o := divBox aa bb
    if divTest aa bb o then some o else none
  | .loMin a b => do return minB (← evalBox v a) (← evalBox v b)
  | .hiMax a b => do return maxB (← evalBox v a) (← evalBox v b)
  | .square a => do
    let aa ← evalBox v a
    let o := sqBox aa
    if sqTest aa o then some o else none
  | .root a => do
    let aa ← evalBox v a
    let o := sqrtBox aa
    if sqrtTest aa o then some o else none
  | .positive a => do return max0 (← evalBox v a)
  | .scale n d a => do
    let aa ← evalBox v a
    let o := scaleBox aa n d
    if scaleTest aa n d o then some o else none

theorem eval_sound (V : ℕ → BoxVal) (v : ℕ → ℝ) (hV : ∀ k, Covers (V k) (v k)) :
    ∀ e o, evalBox V e = some o → Covers o (evalReal v e) := by
  intro e
  induction e with
  | var k => intro o he; simp [evalBox] at he; subst o; exact hV k
  | rat n d =>
    intro o he; dsimp [evalBox] at he
    split at he
    · rename_i h
      simp at he; subst o; exact covers_rat h
    · contradiction
  | plus a b ha hb =>
    intro o he
    cases e1 : evalBox V a <;> cases e2 : evalBox V b <;> simp [evalBox,e1,e2] at he
    subst o
    exact covers_add (ha _ e1) (hb _ e2)
  | minus a b ha hb =>
    intro o he
    cases e1 : evalBox V a <;> cases e2 : evalBox V b <;> simp [evalBox,e1,e2] at he
    subst o
    exact covers_sub (ha _ e1) (hb _ e2)
  | loMin a b ha hb =>
    intro o he
    cases e1 : evalBox V a <;> cases e2 : evalBox V b <;> simp [evalBox,e1,e2] at he
    subst o
    exact covers_min (ha _ e1) (hb _ e2)
  | hiMax a b ha hb =>
    intro o he
    cases e1 : evalBox V a <;> cases e2 : evalBox V b <;> simp [evalBox,e1,e2] at he
    subst o
    exact covers_max (ha _ e1) (hb _ e2)
  | times a b ha hb =>
    intro o he
    cases e1 : evalBox V a <;> cases e2 : evalBox V b <;> simp [evalBox,e1,e2] at he
    obtain ⟨h,rfl⟩ := he
    exact covers_mul (ha _ e1) (hb _ e2) h
  | quot a b ha hb =>
    intro o he
    cases e1 : evalBox V a <;> cases e2 : evalBox V b <;> simp [evalBox,e1,e2] at he
    obtain ⟨h,rfl⟩ := he
    exact covers_div (ha _ e1) (hb _ e2) h
  | square a ha =>
    intro o he
    cases e1 : evalBox V a <;> simp [evalBox,e1] at he
    obtain ⟨h,rfl⟩ := he
    exact covers_sq (ha _ e1) h
  | root a ha =>
    intro o he
    cases e1 : evalBox V a <;> simp [evalBox,e1] at he
    obtain ⟨h,rfl⟩ := he
    exact covers_sqrt (ha _ e1) h
  | positive a ha =>
    intro o he
    cases e1 : evalBox V a <;> simp [evalBox,e1] at he
    subst o
    exact covers_max0 (ha _ e1)
  | scale n d a ha =>
    intro o he
    cases e1 : evalBox V a <;> simp [evalBox,e1] at he
    obtain ⟨h,rfl⟩ := he
    exact covers_scale (ha _ e1) h

#print axioms eval_sound
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section
open Expr

def Eparam : Expr := .var 0
def Xparam : Expr := .var 1
def Tparam : Expr := .var 2
def Pparam : Expr := .var 3
def Fparam : Expr := .var 4
def ee (n : ℤ) : Expr := .rat n 1
def goalC : Expr := .rat 569 2500
def diamC : Expr := root (ee 3) |> times (scale 3 1 goalC)
def diam2 : Expr := square diamC
def maxArea : Expr := scale 1 4 (times (root (ee 3)) diam2)
def regularVol : Expr := quot (times diamC diam2) (scale 6 1 (root (ee 2)))
def heronC (z : Expr) : Expr :=
  scale 1 4 (times diam2 (root (positive (minus (minus (ee 3) (scale 2 1 z)) (square z)))))
def xiLo : Expr := quot Eparam (plus (ee 2) Eparam)
def xiHi : Expr := scale 1 2 Eparam
def shapeT : Expr :=
  let U := positive (minus xiHi Xparam)
  let gap := positive (minus Xparam xiLo)
  let n1 := times (minus (ee 1) Eparam) U
  let n2 := minus (scale 1 4 (square Eparam))
    (quot (times (square (plus (ee 2) Eparam)) gap) (scale 4 1 (minus (ee 1) Eparam)))
  positive (hiMax n1 n2)
def shapeP : Expr := loMin Eparam (quot (scale 4 1 Tparam) Eparam)
def shapeF : Expr := positive (minus (scale 6 1 Tparam) (scale 1 3 (square Eparam)))

def lowerExpr : Expr :=
  let L := plus (ee 1) (scale 1 2 Eparam)
  let rr := minus (ee 1) (times diamC (root (scale 1 8 (minus (ee 3) Xparam))))
  let A := heronC Eparam
  let ST := scale 2 1 (plus maxArea A)
  let m := minus (ee 1) (scale 1 6 Eparam)
  let M3 := times (square m) m
  let uf := loMin M3 (plus (minus M3 (scale 1 2 (times m Fparam)))
    (quot (times Fparam (root Fparam)) (scale 3 1 (root (ee 6)))))
  let Vupper := times regularVol (root uf)
  let Vlower := times regularVol (root (times (minus (ee 1) Eparam) L))
  let H := times (quot diamC (root (ee 2))) (root (minus m (quot (scale 2 1 Tparam) (scale 3 1 L))))
  let f := quot (square (minus (ee 1) H)) (times H (plus (ee 1) H))
  let Q := scale 3 1 (times Vlower f)
  let J := quot (times Vupper (times Eparam (square Eparam)))
    (scale 8 1 (square (minus (ee 1) Eparam)))
  let loss := hiMax (scale 1 3 Q) (scale 1 2 (minus Q J))
  let vv := scale 3 1 Vupper
  let PP := fun s w => times s (square (positive (minus rr (quot (times vv w) s))))
  let tot := PP ST (ee 1)
  let SA := scale 2 1 (heronC (positive (minus Eparam Pparam)))
  let SB := scale 2 1 A
  let ℓ := scale 1 4 (plus (ee 1) Xparam)
  let W := loMin (quot (scale 2 1 ℓ) (plus (ee 1) Pparam)) (quot SA (plus SA SB))
  let group := plus (PP SA W) (PP SB (minus (ee 1) W))
  let bonus := quot (times (scale 19 27 rr) (hiMax tot group)) maxArea
  plus (plus (scale 1 3 (times rr ST)) bonus) loss

def boxInputs (e x : BoxVal) (t p f : ℤ) : ℕ → BoxVal
  | 0 => e
  | 1 => x
  | 2 => gridPoint t
  | 3 => gridPoint p
  | _ => gridPoint f
def realInputs (e x t p f : ℝ) : ℕ → ℝ
  | 0 => e
  | 1 => x
  | 2 => t
  | 3 => p
  | _ => f
def clippedLo (z : Option BoxVal) : ℤ := match z with
  | none => 0
  | some o => max 0 o.lo
def testLower (B : Option BoxVal) (t : ℤ) : Bool := match B with
  | none => false
  | some o => decide (t≤o.lo)
def beatC (B : Option BoxVal) : Bool := match B with
  | none => false
  | some o => decide (569*grid < 2500*o.lo)

def paramTest (e x : BoxVal) (t p f : ℤ) : Bool :=
  let V := boxInputs e x t p f
  decide (0≤t ∧ 0≤p ∧ 0≤f) &&
    testLower (evalBox V shapeT) t &&
    (decide (p=0) || testLower (evalBox V shapeP) p) &&
    testLower (evalBox V shapeF) f &&
    beatC (evalBox V lowerExpr)
def rejectsLo (e x : BoxVal) : Bool := match evalBox (boxInputs e x 0 0 0) xiLo with
  | none => false
  | some o => decide (x.hi<o.lo)
def rejectsHi (e x : BoxVal) : Bool := match evalBox (boxInputs e x 0 0 0) xiHi with
  | none => false
  | some o => decide (o.hi<x.lo)

def scalarWitness (e x : ℝ) : Prop :=
  ∃ t p f : ℝ,
    0≤t ∧ t≤evalReal (realInputs e x 0 0 0) shapeT ∧
    0≤p ∧ p≤e ∧ e*p≤4*t ∧
    0≤f ∧ f≤evalReal (realInputs e x t p 0) shapeF ∧
    569/2500 < evalReal (realInputs e x t p f) lowerExpr

end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section

theorem inputs_cover {e x : BoxVal} {E X : ℝ} (hE : Covers e E) (hX : Covers x X) (t p f : ℤ) :
    ∀ k, Covers (boxInputs e x t p f k) (realInputs E X ((t:ℝ)/grid) ((p:ℝ)/grid) ((f:ℝ)/grid) k) := by
  intro k
  rcases k with _|k
  · exact hE
  rcases k with _|k
  · exact hX
  rcases k with _|k
  · exact covers_gridPoint t
  rcases k with _|k
  · exact covers_gridPoint p
  exact covers_gridPoint f

theorem testLower_sound {V : ℕ → BoxVal} {v : ℕ → ℝ} (hc : ∀ k, Covers (V k) (v k))
    (r : Expr) (k : ℤ) (h : testLower (evalBox V r) k = true) :
    (k:ℝ)/(grid:ℝ) ≤ evalReal v r := by
  cases he : evalBox V r with
  | none => simp [testLower,he] at h
  | some o =>
    have hm := (eval_sound V v hc r o he).1
    have h' : k≤o.lo := by simpa [testLower,he] using h
    exact (div_le_iff₀ grid_pos).2 (by
      rw [mul_comm]
      exact (show (k:ℝ)≤o.lo by exact_mod_cast h').trans hm)

theorem beatC_sound {V : ℕ → BoxVal} {v : ℕ → ℝ} (hc : ∀ k, Covers (V k) (v k))
    (r : Expr) (h : beatC (evalBox V r) = true) :
    (569/2500:ℝ) < evalReal v r := by
  cases he : evalBox V r with
  | none => simp [beatC,he] at h
  | some o =>
    have hm := (eval_sound V v hc r o he).1
    have h' : 569*grid < 2500*o.lo := by simpa [beatC,he] using h
    have ht : (569:ℝ)*(grid:ℝ) < 2500*(o.lo:ℝ) := by exact_mod_cast h'
    have hd : (569/2500:ℝ)*(grid:ℝ)<o.lo := by linarith only [ht]
    apply lt_of_mul_lt_mul_right _ grid_pos.le
    exact hd.trans_le (by simpa only [mul_comm] using hm)

theorem param_sound {e x : BoxVal} {E X : ℝ} (hE : Covers e E) (hX : Covers x X) (he : 0≤E)
    (t p f : ℤ) (h : paramTest e x t p f = true) : scalarWitness E X := by
  unfold paramTest at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hh,hT⟩, hP⟩,hF⟩,hL⟩ := h
  obtain ⟨ht,hp,hf⟩ := hh
  let B := boxInputs e x t p f
  let T := (t:ℝ)/(grid:ℝ)
  let P := (p:ℝ)/(grid:ℝ)
  let F := (f:ℝ)/(grid:ℝ)
  let V := realInputs E X T P F
  have hcover : ∀ k, Covers (B k) (V k) := inputs_cover hE hX t p f
  have tpos : 0≤T := div_nonneg (by exact_mod_cast ht) grid_pos.le
  have ppos : 0≤P := div_nonneg (by exact_mod_cast hp) grid_pos.le
  have fpos : 0≤F := div_nonneg (by exact_mod_cast hf) grid_pos.le
  have hPlim : P≤E ∧ E*P≤4*T := by
    rw [Bool.or_eq_true,decide_eq_true_eq] at hP
    rcases hP with h0|hP
    · have hZ : P=0 := by simp [P,h0]
      rw [hZ,mul_zero]
      exact ⟨he,by positivity⟩
    have hP' : P≤min E (4*T/E) := by
      simpa [shapeP,Eparam,Tparam,evalReal,V,realInputs,P] using testLower_sound hcover shapeP p hP
    refine ⟨hP'.trans (min_le_left _ _),?_⟩
    rcases he.eq_or_lt with h0|he0
    · rw [← h0,zero_mul]; positivity
    have ht' := (le_div_iff₀ he0).1 (hP'.trans (min_le_right _ _))
    nlinarith only [ht']
  refine ⟨T,P,F,tpos,?_,ppos,hPlim.1,hPlim.2,fpos,?_,beatC_sound hcover lowerExpr hL⟩
  · exact testLower_sound hcover shapeT t hT
  · exact testLower_sound hcover shapeF f hF

theorem not_rejectLo {e x : BoxVal} {E X : ℝ} (hE : Covers e E) (hX : Covers x X)
    (hdom : E/(2+E)≤X) : rejectsLo e x ≠ true := by
  intro h
  unfold rejectsLo at h
  let B := boxInputs e x 0 0 0
  let V := realInputs E X (0/grid) (0/grid) (0/grid)
  have hc : ∀ k, Covers (B k) (V k) := by simpa [B,V] using inputs_cover hE hX 0 0 0
  cases h' : evalBox B xiLo with
  | none =>
    change (match evalBox B xiLo with | none => false | some z => decide (x.hi<z.lo)) = true at h
    simp [h'] at h
  | some o =>
    change (match evalBox B xiLo with | none => false | some z => decide (x.hi<z.lo)) = true at h
    simp [h'] at h
    have hk := compare_boxes (eval_sound B V hc _ _ h') hX h
    have hbad : X < E/(2+E) := by simpa [xiLo,Eparam,ee,evalReal,realInputs,V] using hk
    exact (not_lt_of_ge hdom) hbad

theorem not_rejectHi {e x : BoxVal} {E X : ℝ} (hE : Covers e E) (hX : Covers x X)
    (hdom : X≤E/2) : rejectsHi e x ≠ true := by
  intro h
  unfold rejectsHi at h
  let B := boxInputs e x 0 0 0
  let V := realInputs E X (0/grid) (0/grid) (0/grid)
  have hc : ∀ k, Covers (B k) (V k) := by simpa [B,V] using inputs_cover hE hX 0 0 0
  cases h' : evalBox B xiHi with
  | none =>
    change (match evalBox B xiHi with | none => false | some z => decide (z.hi<x.lo)) = true at h
    simp [h'] at h
  | some o =>
    change (match evalBox B xiHi with | none => false | some z => decide (z.hi<x.lo)) = true at h
    simp [h'] at h
    have hk := compare_boxes hX (eval_sound B V hc _ _ h') h
    have hbad : (1/2:ℝ)*E < X := by simpa [xiHi,Eparam,evalReal,realInputs,V] using hk
    linarith only [hbad,hdom]

end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
noncomputable section

def mid (e : BoxVal) : ℤ := (e.lo+e.hi)/2
def lowerHalf (e : BoxVal) : BoxVal := ⟨e.lo,mid e⟩
def upperHalf (e : BoxVal) : BoxVal := ⟨mid e,e.hi⟩

theorem covers_split {e : BoxVal} {x : ℝ} (h : Covers e x) :
    Covers (lowerHalf e) x ∨ Covers (upperHalf e) x := by
  rcases le_total ((grid:ℝ)*x) (mid e:ℝ) with h'|h'
  · exact Or.inl ⟨h.1,h'⟩
  · exact Or.inr ⟨h',h.2⟩

inductive Checked : BoxVal → BoxVal → Type where
  | accept {e x} (t p f : ℤ) (h : paramTest e x t p f = true) : Checked e x
  | rejectLo {e x} (h : rejectsLo e x = true) : Checked e x
  | rejectHi {e x} (h : rejectsHi e x = true) : Checked e x
  | splitE {e x} (low : Checked (lowerHalf e) x) (high : Checked (upperHalf e) x) : Checked e x
  | splitX {e x} (low : Checked e (lowerHalf x)) (high : Checked e (upperHalf x)) : Checked e x

theorem Checked.sound {e x : BoxVal} (C : Checked e x) {E X : ℝ}
    (hE : Covers e E) (hX : Covers x X) (he : 0≤E) (hl : E/(2+E)≤X) (hh : X≤E/2) :
    scalarWitness E X := by
  induction C with
  | accept t p f h => exact param_sound hE hX he t p f h
  | rejectLo h => exact False.elim (not_rejectLo hE hX hl h)
  | rejectHi h => exact False.elim (not_rejectHi hE hX hh h)
  | splitE low high hlow hhigh =>
    rcases covers_split hE with h|h
    · exact hlow h hX
    · exact hhigh h hX
  | splitX low high hlow hhigh =>
    rcases covers_split hX with h|h
    · exact hlow hE h
    · exact hhigh hE h

#print axioms Checked.sound
end
end OSP.PalCircumcontact
