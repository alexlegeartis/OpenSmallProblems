import Init

namespace OSP.OneSampleForecast

abbrev Weights := Nat × Nat
abbrev Odds := Nat × Nat
abbrev Ratio := Nat × Nat

inductive Experiment where
  | A | B

/-- Uniform prior over four entries. Each entry stores the target and twice
the success probability of its Bernoulli draw. -/
def states : Experiment → List (Bool × Nat)
  | .A => [(true,0),(true,2),(false,1),(false,1)]
  | .B => [(true,1),(true,1),(false,1),(false,1)]

def outcome (m : Nat) (x : Bool) : Nat := if x then m else 2-m

def mass (e : Experiment) (t : Bool) (xs : List Bool) : Nat :=
  ((states e).map (fun (y,n) => if y=t then ((xs.map (outcome n)).prod) else 0)).sum

/-- Both stages use common mass denominator sixteen. -/
def first (e : Experiment) (x : Bool) : Weights := (2*mass e true [x],2*mass e false [x])
def second (e : Experiment) (xy : Bool × Bool) : Weights :=
  (mass e true [xy.1,xy.2], mass e false [xy.1,xy.2])

theorem identical_first (x : Bool) : first .A x = first .B x := by cases x <;> decide

theorem second_table_A (xy : Bool × Bool) :
    second .A xy = if xy.1=xy.2 then (4,2) else (0,2) := by
  rcases xy with ⟨x,y⟩
  cases x <;> cases y <;> decide

theorem second_table_B (xy : Bool × Bool) : second .B xy=(2,2) := by
  rcases xy with ⟨x,y⟩
  cases x <;> cases y <;> decide

/-- Maximum of this weighted likelihood is minimum log loss: take negative
log and divide by the common mass denominator. Zero exponents give one. -/
def score (m : Weights) (q : Odds) : Ratio :=
  (q.1^m.1*q.2^m.2,(q.1+q.2)^(m.1+m.2))

def rle (x y : Ratio) : Prop := x.1*y.2 ≤ y.1*x.2
def rlt (x y : Ratio) : Prop := x.1*y.2 < y.1*x.2
def req (x y : Ratio) : Prop := x.1*y.2 = y.1*x.2

def valid (q : Odds) : Prop := 0<q.1+q.2

def optimal (m : Weights) (q : Odds) : Prop :=
  valid q ∧ ∀ q', valid q' → rle (score m q') (score m q)

theorem int_square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have he : (-x)*(-x)=x*x := by grind
    simpa [he] using Int.mul_nonneg hn hn

theorem opt_fair : optimal (1,1) (1,1) := by
  refine ⟨by simp [valid],?_⟩
  intro q _
  rcases q with ⟨u,v⟩
  have hh : 0 ≤ ((u:Int)-v)*((u:Int)-v) := int_square_nonneg _
  have h2 : 4*((u:Int)*v)≤((u:Int)+v)^2 := by grind
  have h3 : 4*(u*v)≤(u+v)^2 := Int.ofNat_le.mp (by simpa using h2)
  simpa [rle,score,Nat.mul_comm] using h3

theorem opt_two_to_one : optimal (2,1) (2,1) := by
  refine ⟨by simp [valid],?_⟩
  intro q _
  rcases q with ⟨u,v⟩
  have hn : (0:Int) ≤ 4*(u:Int)+v := by omega
  have hh := Int.mul_nonneg (int_square_nonneg ((u:Int)-2*v)) hn
  have h2 : (u:Int)^2*v*27≤4*((u:Int)+v)^3 := by
    have e : 4*((u:Int)+v)^3-(u:Int)^2*v*27 =
        ((u:Int)-2*v)*((u:Int)-2*v)*(4*(u:Int)+v) := by grind
    omega
  have h3 : u^2*v*27≤4*(u+v)^3 := Int.ofNat_le.mp (by simpa using h2)
  simpa [rle,score] using h3

theorem opt_zero : optimal (0,1) (0,1) := by
  refine ⟨by simp [valid],?_⟩
  intro q _
  rcases q with ⟨u,v⟩
  simp [rle,score]

theorem opt_scale (a b k : Nat) (q : Odds) (h : optimal (a,b) q) :
    optimal (a*k,b*k) q := by
  refine ⟨h.1,?_⟩
  intro p hp
  have hh := h.2 p hp
  unfold rle score at hh ⊢
  dsimp at hh ⊢
  rw [← Nat.add_mul]
  simpa only [Nat.mul_pow,Nat.pow_mul] using Nat.pow_le_pow_left hh k

def fair (_ : Bool) : Odds := (1,1)
def policyA (xy : Bool × Bool) : Odds := if xy.1=xy.2 then (2,1) else (0,1)
def policyB (_ : Bool × Bool) : Odds := (1,1)

theorem first_pointwise (e : Experiment) (x : Bool) : optimal (first e x) (fair x) := by
  have hh := opt_scale 1 1 4 (1,1) opt_fair
  cases e <;> cases x <;> exact hh

theorem second_A_pointwise (xy : Bool × Bool) : optimal (second .A xy) (policyA xy) := by
  rw [second_table_A]
  unfold policyA
  split
  · exact opt_scale 2 1 2 (2,1) opt_two_to_one
  · exact opt_scale 0 1 2 (0,1) opt_zero

theorem second_B_pointwise (xy : Bool × Bool) : optimal (second .B xy) (policyB xy) := by
  rw [second_table_B]
  exact opt_scale 1 1 2 (1,1) opt_fair

def rmul (x y : Ratio) : Ratio := (x.1*y.1,x.2*y.2)

theorem rmul_le {a b c d : Ratio} (h₁ : rle a b) (h₂ : rle c d) :
    rle (rmul a c) (rmul b d) := by
  unfold rle rmul at *
  dsimp
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul h₁ h₂

def totalScore {O : Type} (m : O → Weights) (q : O → Odds) : List O → Ratio
  | [] => (1,1)
  | o::os => rmul (score (m o) (q o)) (totalScore m q os)

def best {O : Type} (m : O → Weights) (q : O → Odds) (os : List O) : Prop :=
  (∀ o, valid (q o)) ∧ ∀ p : O → Odds, (∀ o, valid (p o)) →
    rle (totalScore m p os) (totalScore m q os)

theorem best_of_pointwise {O : Type} (m : O → Weights) (q : O → Odds) (os : List O)
    (h : ∀ o, optimal (m o) (q o)) : best m q os := by
  refine ⟨fun o => (h o).1,?_⟩
  intro p hp
  induction os with
  | nil => simp [totalScore,rle]
  | cons o os ih => exact rmul_le ((h o).2 _ (hp o)) ih

def once : List Bool := [false,true]
def twice : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def s1 (e : Experiment) := totalScore (first e) fair once
def s2A := totalScore (second .A) policyA twice
def s2B := totalScore (second .B) policyB twice

theorem all_four_optima :
    best (first .A) fair once ∧ best (first .B) fair once ∧
      best (second .A) policyA twice ∧ best (second .B) policyB twice :=
  ⟨best_of_pointwise _ _ _ (first_pointwise .A), best_of_pointwise _ _ _ (first_pointwise .B),
   best_of_pointwise _ _ _ second_A_pointwise, best_of_pointwise _ _ _ second_B_pointwise⟩

def gainRatio (before after : Ratio) : Ratio := (after.1*before.2,after.2*before.1)

/-- The gain is log(gainRatio)/16. The exact certificates are (4/3)^12
and 1 respectively. The log-ordering therefore differs strictly. -/
theorem exact_gain_comparison :
    req (gainRatio (s1 .A) s2A) (4^12,3^12) ∧
    req (gainRatio (s1 .B) s2B) (1,1) ∧
    rlt (gainRatio (s1 .B) s2B) (gainRatio (s1 .A) s2A) := by unfold req rlt; decide

def optimalSecond : Experiment → Ratio
  | .A => s2A
  | .B => s2B

def hasGain (e : Experiment) : Prop := rlt (1,1) (gainRatio (s1 e) (optimalSecond e))

theorem gain_status : hasGain .A ∧ ¬ hasGain .B := by
  unfold hasGain rlt
  decide

theorem finite_counterexample :
    ¬ ∃ infer : (Bool → Weights) → Bool,
      ∀ e, infer (first e)=true ↔ hasGain e := by
  rintro ⟨f,h⟩
  have hA := (h .A).mpr gain_status.1
  have hB : f (first .B)≠true := fun hf => gain_status.2 ((h .B).mp hf)
  have he : first .A=first .B := funext identical_first
  exact hB (he ▸ hA)

#print axioms OSP.OneSampleForecast.finite_counterexample
#print axioms OSP.OneSampleForecast.all_four_optima
#print axioms OSP.OneSampleForecast.exact_gain_comparison

end OSP.OneSampleForecast
