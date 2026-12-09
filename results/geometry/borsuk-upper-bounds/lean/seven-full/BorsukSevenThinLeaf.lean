import BorsukSevenThinBoxTree
namespace OSP.Borsuk.ThinCertificate

structure ScalarGate where
  ell : ℚ
  U : ℚ
  A : ℚ
  target : ℚ
deriving Inhabited

structure QPLeaf where
  branch : Nat
  q2 : ℚ := 0
  tau : ℚ := 0
deriving Inhabited

def center7 (u s d : ℚ) : ℚ :=
  let x := s-u
  let y := -u-d
  x*x+y*y+4*u*u-(x+y-4*u)^2/7

def raw7 (u s d : ℚ) : ℚ := (s-u)^2+(-u-d)^2+4*u^2

def endpoint (target tau u s d ell qk qj W : ℚ) (second : Bool) : Bool :=
  if second then decide (
     2*((1+tau^2/(1-tau))*raw7 u s d+
       2*max (s-u) 0*(ell-qk)*(u/qj+W/qj^2))<target)
  else decide (2*center7 u s d < target*(1-tau))

def corners (g : ScalarGate) (p qk qj tau : ℚ) (same second : Bool) : Bool :=
  let W := if same then 0 else g.A*(g.ell-p)
  [0,g.U].all fun u =>
    [0,((1-p)*u+W)/qk].all fun s =>
      [0,W/qj].all fun d =>
        endpoint g.target tau u s d g.ell qk qj W second

def pLower (b : QPBox) : ℚ := max b.pl ((1-b.qh)/6)
def incidentCap (g : ScalarGate) (b : QPBox) : ℚ :=
  let p := pLower b
  g.ell*(1-2*b.ql)+b.ql^2-p^2
def remainingMass (b : QPBox) : ℚ := 1-b.qh-b.ph

def qLowerOK (g : ScalarGate) (b : QPBox) (v : ℚ) : Bool :=
  decide (v≤b.ql) || decide (v≤1-b.qh-5*b.ph) ||
    decide (0≤remainingMass b-5*v ∧
      4*(5*incidentCap g b-(remainingMass b)^2)≤(remainingMass b-5*v)^2)

def acceptRoot (g : ScalarGate) (b : QPBox) (a : QPLeaf) : Bool :=
  decide (0<b.ql ∧ 0<a.q2 ∧ 0≤a.tau ∧ a.tau<1 ∧ b.ql≤g.ell ∧ a.q2≤g.ell ∧
    g.ell≥0 ∧ g.U≥0 ∧ g.A≥0 ∧ g.target>0 ∧ 0≤pLower b ∧ pLower b≤g.ell ∧
    0≤remainingMass b ∧ (g.ell/b.ql-1)*(g.ell/a.q2-1)≤a.tau^2) &&
    qLowerOK g b a.q2 &&
    corners g (pLower b) b.ql b.ql a.tau true false &&
    (corners g (pLower b) b.ql a.q2 a.tau false false ||
     corners g (pLower b) b.ql a.q2 a.tau false true) &&
    (corners g (pLower b) a.q2 b.ql a.tau false false ||
     corners g (pLower b) a.q2 b.ql a.tau false true)

def leafOK (g : ScalarGate) (b : QPBox) (a : QPLeaf) : Bool :=
  match a.branch with
  | 0 => decide (b.qh<b.ql ∨ b.ph<pLower b)
  | 1 => decide (0≤remainingMass b ∧ 0≤pLower b ∧ 5*incidentCap g b<(remainingMass b)^2)
  | 2 => decide (g.ell<a.q2 ∧ 0≤remainingMass b ∧ 0≤pLower b) && qLowerOK g b a.q2
  | 3 => acceptRoot g b a
  | 4 => decide (g.ell<1/7)
  | _ => false

end OSP.Borsuk.ThinCertificate
