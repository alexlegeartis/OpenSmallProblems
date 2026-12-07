import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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
namespace OSP.OneSampleForecast
open scoped BigOperators
open Finset

noncomputable def entropy (q : ℝ) : ℝ := -q * Real.log q - (1-q)*Real.log (1-q)

def Admissible (a b q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ (0<a → 0<q) ∧ (0<b → q<1)

noncomputable def crossEntropy (a b q : ℝ) : ℝ := -a * Real.log q - b*Real.log (1-q)

noncomputable def extendedLoss (a b q : ℝ) : WithTop ℝ := by
  classical
  exact if Admissible a b q then (crossEntropy a b q : WithTop ℝ) else ⊤

theorem posterior_minimizes (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a+b) (q : ℝ) :
    extendedLoss a b (a/(a+b)) ≤ extendedLoss a b q := by
  classical
  set p := a/(a+b) with hp
  have hp0 : 0 ≤ p := div_nonneg ha ht.le
  have hp1 : p ≤ 1 := (div_le_one ht).mpr (by linarith)
  have hpa : p*(a+b)=a := div_mul_cancel₀ a ht.ne'
  have hpb : (1-p)*(a+b)=b := by nlinarith
  have hpad : Admissible a b p := by
    exact ⟨hp0,hp1,fun h => div_pos h ht,fun h => (div_lt_one ht).mpr (by linarith)⟩
  unfold extendedLoss
  rw [if_pos hpad]
  by_cases hq : Admissible a b q
  · rw [if_pos hq, WithTop.coe_le_coe]
    unfold crossEntropy
    by_cases he : a=0
    · have he' : p=0 := by simp [hp,he]
      rw [he,he']
      have hb' : 0 < b := by linarith
      have hl : Real.log (1-q) ≤ 0 := Real.log_nonpos (by linarith [hq.2.2.2 hb']) (by linarith [hq.1])
      simp only [neg_zero, zero_mul, sub_zero, Real.log_one, mul_zero]
      nlinarith
    · by_cases hf : b=0
      · have hf' : p=1 := by simp [hp,hf,he]
        rw [hf,hf']
        have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm he)
        have hl := Real.log_nonpos (hq.2.2.1 ha').le hq.2.1
        simp only [mul_zero, Real.log_one, zero_mul, sub_zero]
        nlinarith
      · have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm he)
        have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm hf)
        have hpp := hpad.2.2.1 ha'
        have hps : 0<1-p := by linarith [hpad.2.2.2 hb']
        have hqp := hq.2.2.1 ha'
        have hqs : 0<1-q := by linarith [hq.2.2.2 hb']
        have h₁ := Real.log_le_sub_one_of_pos (div_pos hqp hpp)
        have h₂ := Real.log_le_sub_one_of_pos (div_pos hqs hps)
        rw [Real.log_div hqp.ne' hpp.ne'] at h₁
        rw [Real.log_div hqs.ne' hps.ne'] at h₂
        have h₁' := mul_le_mul_of_nonneg_left h₁ ha
        have h₂' := mul_le_mul_of_nonneg_left h₂ hb
        have e₁ : a*(q/p)=q*(a+b) := by
          calc
            _ = (q/p)*p*(a+b) := by simpa only [mul_assoc, hpa] using (mul_comm a (q/p))
            _ = _ := by rw [div_mul_cancel₀ q hpp.ne']
        have e₂ : b*((1-q)/(1-p))=(1-q)*(a+b) := by
          calc
            _ = ((1-q)/(1-p))*(1-p)*(a+b) := by simpa only [mul_assoc, hpb] using (mul_comm b ((1-q)/(1-p)))
            _ = _ := by rw [div_mul_cancel₀ (1-q) hps.ne']
        simp only [mul_sub,e₁] at h₁'
        simp only [mul_sub,e₂] at h₂'
        linarith
  · simp [hq]

noncomputable def wtrue (m : Weights) : ℝ := (m.1 : ℝ)/16
noncomputable def wfalse (m : Weights) : ℝ := (m.2 : ℝ)/16
noncomputable def posterior (m : Weights) : ℝ := wtrue m / (wtrue m+wfalse m)
noncomputable def expectedLogLoss {O : Type} [Fintype O]
    (m : O → Weights) (q : O → ℝ) : WithTop ℝ :=
  ∑ o, extendedLoss (wtrue (m o)) (wfalse (m o)) (q o)

noncomputable def bayesRisk {O : Type} [Fintype O] (m : O → Weights) : ℝ :=
  ∑ o, crossEntropy (wtrue (m o)) (wfalse (m o)) (posterior (m o))

theorem bayesRisk_is_min {O : Type} [Fintype O] (m : O → Weights)
    (h : ∀ o, 0 < wtrue (m o)+wfalse (m o)) :
    IsLeast (Set.range (expectedLogLoss m)) (bayesRisk m : WithTop ℝ) := by
  classical
  have ea (o) : extendedLoss (wtrue (m o)) (wfalse (m o)) (posterior (m o)) =
       (crossEntropy (wtrue (m o)) (wfalse (m o)) (posterior (m o)) : WithTop ℝ) := by
    have ha : 0 ≤ wtrue (m o) := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hb : 0 ≤ wfalse (m o) := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    unfold extendedLoss
    apply if_pos
    exact ⟨div_nonneg ha (h o).le, (div_le_one (h o)).mpr (by linarith),
      fun hp => div_pos hp (h o), fun hp => (div_lt_one (h o)).mpr (by linarith)⟩
  have atBayes : expectedLogLoss m (fun o => posterior (m o)) = (bayesRisk m : WithTop ℝ) := by
    simp only [expectedLogLoss, bayesRisk, ea, WithTop.coe_sum]
  refine ⟨⟨fun o => posterior (m o), atBayes⟩, ?_⟩
  intro r hr
  obtain ⟨q,rfl⟩ := hr
  rw [← atBayes]
  apply Finset.sum_le_sum
  intro o _
  exact posterior_minimizes _ _ (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (h o) _

theorem firstRisk (e : Experiment) : bayesRisk (first e) = Real.log 2 := by
  cases e <;>
    norm_num [bayesRisk,Fintype.sum_bool,posterior,wtrue,wfalse,crossEntropy,first,mass,states,outcome]
  all_goals
    rw [show (1/2 : ℝ) = 2⁻¹ by norm_num,Real.log_inv]
    ring

theorem secondRiskB : bayesRisk (second .B) = Real.log 2 := by
  norm_num [bayesRisk,Fintype.sum_prod_type,Fintype.sum_bool,posterior,wtrue,wfalse,crossEntropy,
    second,mass,states,outcome]
  rw [show (1/2 : ℝ) = 2⁻¹ by norm_num,Real.log_inv]
  ring

theorem secondRiskA : bayesRisk (second .A) =
    Real.log 2 - (3/4) * Real.log (4/3) := by
  norm_num [bayesRisk,Fintype.sum_prod_type,Fintype.sum_bool,posterior,wtrue,wfalse,crossEntropy,
    second,mass,states,outcome]
  rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    show (1/3 : ℝ) = 3⁻¹ by norm_num,Real.log_inv,
    Real.log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
      (by norm_num : (2:ℝ) ≠ 0)]
  ring

noncomputable def logGain (e : Experiment) := bayesRisk (first e) - bayesRisk (second e)

theorem real_log_loss_counterexample :
    first .A = first .B ∧
    (∀ e, IsLeast (Set.range (expectedLogLoss (first e))) (bayesRisk (first e) : WithTop ℝ) ∧
          IsLeast (Set.range (expectedLogLoss (second e))) (bayesRisk (second e) : WithTop ℝ)) ∧
    logGain .A = (3/4) * Real.log (4/3) ∧ logGain .B = 0 ∧ 0 < logGain .A := by
  refine ⟨funext identical_first,?_,?_,?_,?_⟩
  · intro e
    constructor <;> apply bayesRisk_is_min
    · intro o; cases e <;> cases o <;> norm_num [wtrue,wfalse,first,mass,states,outcome]
    · rintro ⟨x,y⟩
      cases e <;> cases x <;> cases y <;> norm_num [wtrue,wfalse,second,mass,states,outcome]
  · rw [logGain,firstRisk,secondRiskA]; ring
  · rw [logGain,firstRisk,secondRiskB]; ring
  · rw [logGain,firstRisk,secondRiskA]
    have h := Real.log_pos (show (1:ℝ)<4/3 by norm_num)
    linarith

theorem no_log_gain_rule :
    ¬ ∃ f : (Bool → Weights) → Bool, ∀ e, f (first e)=true ↔ 0 < logGain e := by
  obtain ⟨h,_,_,hb,ha⟩ := real_log_loss_counterexample
  rintro ⟨f,hf⟩
  have hA := (hf .A).mpr ha
  rw [h] at hA
  have hB := (hf .B).mp hA
  rw [hb] at hB
  exact (lt_irrefl 0) hB

section Combine
variable {Θ X Y : Type} [Fintype Θ]

noncomputable def marginal (p : Θ → ℝ) {O : Type} (k : Θ → O → ℝ) (o : O) : ℝ :=
  ∑ i, p i * k i o

noncomputable def blockPosterior (p : Θ → ℝ) {O : Type}
    (k : Θ → O → ℝ) (o : O) (i : Θ) : ℝ :=
  p i * k i o / marginal p k o

noncomputable def conditionalJoint (a : Θ → X → ℝ) (b : Θ → Y → ℝ)
    (i : Θ) (o : X × Y) : ℝ := a i o.1 * b i o.2

noncomputable def fusionWeight (p r s : Θ → ℝ) : ℝ :=
  ∑ i, r i * s i / p i

noncomputable def fused (p r s : Θ → ℝ) (i : Θ) : ℝ :=
  (r i * s i / p i) / fusionWeight p r s

theorem fusion_for_pos_marginals
    (p : Θ → ℝ) (a : Θ → X → ℝ) (b : Θ → Y → ℝ) (x : X) (y : Y)
    (hp : ∀ i, 0 < p i) (hx : marginal p a x ≠ 0) (hy : marginal p b y ≠ 0) :
    let r := blockPosterior p a x
    let s := blockPosterior p b y
    marginal p (conditionalJoint a b) (x,y) =
        (marginal p a x * marginal p b y) * fusionWeight p r s ∧
    blockPosterior p (conditionalJoint a b) (x,y) = fused p r s := by
  dsimp only
  have scale (i) :
      p i * conditionalJoint a b i (x,y) =
        (marginal p a x * marginal p b y) *
          (blockPosterior p a x i * blockPosterior p b y i / p i) := by
    unfold blockPosterior conditionalJoint
    field_simp [(hp i).ne', hx,hy]
  have hsum : marginal p (conditionalJoint a b) (x,y) =
        (marginal p a x * marginal p b y) *
          fusionWeight p (blockPosterior p a x) (blockPosterior p b y) := by
    unfold marginal fusionWeight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => scale i)
  refine ⟨hsum,funext fun i => ?_⟩
  unfold fused
  conv_lhs => unfold blockPosterior; rw [hsum,scale]
  rw [mul_comm (marginal p a x * marginal p b y) _, 
    mul_comm (marginal p a x * marginal p b y) _,
    mul_div_mul_right _ _ (mul_ne_zero hx hy)]

private theorem entry_zero_of_marginal_zero
    (p : Θ → ℝ) {O : Type} (a : Θ → O → ℝ) (x : O)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 ≤ a i x)
    (hx : marginal p a x = 0) (i : Θ) : a i x = 0 := by
  have b : 0 ≤ p i * a i x := mul_nonneg (hp i).le (ha i)
  have c : p i * a i x ≤ marginal p a x := by
    unfold marginal
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (ha j)) (Finset.mem_univ i)
  rw [hx] at c
  exact (mul_eq_zero.mp (le_antisymm c b)).resolve_left (hp i).ne'

theorem fusion_law
    (p : Θ → ℝ) (a : Θ → X → ℝ) (b : Θ → Y → ℝ) (x : X) (y : Y)
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 ≤ a i x) (hb : ∀ i, 0 ≤ b i y) :
    marginal p (conditionalJoint a b) (x,y) =
      (marginal p a x * marginal p b y) *
        fusionWeight p (blockPosterior p a x) (blockPosterior p b y) := by
  by_cases hx : marginal p a x = 0
  · simp [marginal,conditionalJoint, entry_zero_of_marginal_zero p a x hp ha hx]
  · by_cases hy : marginal p b y = 0
    · simp [marginal,conditionalJoint, entry_zero_of_marginal_zero p b y hp hb hy]
    · exact (fusion_for_pos_marginals p a b x y hp hx hy).1

/-- Exact test-function formulation of the law of the combined posterior:
independent marginal observations followed by Bayes reweighting. Functions
of posterior pairs in particular do not observe either raw block. -/
theorem combined_posterior_law [Fintype X] [Fintype Y]
    (p : Θ → ℝ) (a : Θ → X → ℝ) (b : Θ → Y → ℝ)
    (hp : ∀ i, 0 < p i) (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i y, 0 ≤ b i y)
    (Φ : (Θ → ℝ) → (Θ → ℝ) → (Θ → ℝ) → ℝ) :
    (∑ x, ∑ y, marginal p (conditionalJoint a b) (x,y) *
      Φ (blockPosterior p a x) (blockPosterior p b y)
        (blockPosterior p (conditionalJoint a b) (x,y))) =
    ∑ x, ∑ y, (marginal p a x * marginal p b y) *
      fusionWeight p (blockPosterior p a x) (blockPosterior p b y) *
      Φ (blockPosterior p a x) (blockPosterior p b y)
        (fused p (blockPosterior p a x) (blockPosterior p b y)) := by
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [fusion_law p a b x y hp (fun i => ha i x) (fun i => hb i y)]
  by_cases hx : marginal p a x = 0
  · simp [hx]
  · by_cases hy : marginal p b y = 0
    · simp [hy]
    · rw [(fusion_for_pos_marginals p a b x y hp hx hy).2]

end Combine

def target (i : Fin 4) : Bool := i.val < 2

noncomputable def bernoulliParameter (e : Experiment) (i : Fin 4) : ℝ :=
  match e with
  | .A => if i.val=0 then 0 else if i.val=1 then 1 else 1/2
  | .B => 1/2

noncomputable def draw (e : Experiment) (i : Fin 4) (x : Bool) : ℝ :=
  if x then bernoulliParameter e i else 1-bernoulliParameter e i

noncomputable def lawOne (e : Experiment) (x y : Bool) : ℝ :=
  ∑ i : Fin 4, if target i = y then (1/4)*draw e i x else 0

noncomputable def lawTwo (e : Experiment) (x₁ x₂ y : Bool) : ℝ :=
  ∑ i : Fin 4, if target i = y then (1/4)*draw e i x₁*draw e i x₂ else 0

noncomputable def weight (m : Weights) (b : Bool) : ℝ := if b then wtrue m else wfalse m

theorem actual_Bernoulli_laws :
    (∀ e x y, lawOne e x y = weight (first e x) y) ∧
    (∀ e x₁ x₂ y, lawTwo e x₁ x₂ y = weight (second e (x₁,x₂)) y) := by
  constructor
  · intro e x y
    cases e <;> cases x <;> cases y <;>
      norm_num [lawOne,Fin.sum_univ_succ,target,draw,bernoulliParameter,weight,wtrue,wfalse,
        first,mass,states,outcome]
  · intro e x₁ x₂ y
    cases e <;> cases x₁ <;> cases x₂ <;> cases y <;>
      norm_num [lawTwo,Fin.sum_univ_succ,target,draw,bernoulliParameter,weight,wtrue,wfalse,
        second,mass,states,outcome]

theorem exact_real_forecasts :
    (∀ e x, posterior (first e x) = 1/2) ∧
    (∀ x y, posterior (second .A (x,y)) = if x=y then 2/3 else 0) ∧
    (∀ x y, posterior (second .B (x,y)) = 1/2) := by
  exact ⟨by intro e x; cases e <;> cases x <;>
         norm_num [posterior,wtrue,wfalse,first,mass,states,outcome],
    by intro x y; cases x <;> cases y <;>
         norm_num [posterior,wtrue,wfalse,second,mass,states,outcome],
    by intro x y; cases x <;> cases y <;>
         norm_num [posterior,wtrue,wfalse,second,mass,states,outcome]⟩

end OSP.OneSampleForecast
#print axioms OSP.OneSampleForecast.actual_Bernoulli_laws
#print axioms OSP.OneSampleForecast.exact_real_forecasts

#print axioms OSP.OneSampleForecast.real_log_loss_counterexample
#print axioms OSP.OneSampleForecast.no_log_gain_rule
#print axioms OSP.OneSampleForecast.combined_posterior_law
