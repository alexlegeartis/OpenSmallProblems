import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace OSP.AlweissCyclic
open scoped BigOperators
open Set Finset
abbrev T := AddCircle (1:ℝ)
set_option linter.style.haveILetI false

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def phase {k d : ℕ} (s : ℕ) (A : Fin k → Fin d → T) (i : Fin k) : T :=
  ∑ j, s^(j.val+1) • A i j

/-- Ordinary-polynomial specialization of Alweiss 1.14 and Definitions 1.8,1.10. -/
def AlweissInput : Prop :=
  ∃ (r : ℕ) (S : Set ℕ) (c : ℕ → Fin r),
    (∀ s ∈ S, 0 < s) ∧
    (∀ s ∈ S, ∀ x : ℕ, 0 < x → ¬ (c x = c (x+s) ∧ c x = c (x+2*s))) ∧
    ∀ (k d : ℕ) (ε : ℝ), 0 < ε → ∀ A : Fin k → Fin d → ℝ,
      ∃ s ∈ S, ∀ i, ‖((∑ j, (s:ℝ)^(j.val+1) * A i j : ℝ) : T)‖ < ε

/-- The authenticated input used from Alweiss's integer theorem: the negation
of topological 2-recurrence (Def. 1.8), and recurrence for the special
generalized polynomials of length one (Defs. 1.11–1.12). -/
def AlweissMonomialInput : Prop :=
  ∃ (r : ℕ) (S : Set ℕ) (c : ℕ → Fin r),
    (∀ s ∈ S, 0 < s) ∧
    (∀ s ∈ S, ∀ x : ℕ, 0 < x → ¬ (c x = c (x+s) ∧ c x = c (x+2*s))) ∧
    ∀ (k d : ℕ) (ε : ℝ), 0 < ε → ∀ A : Fin k → Fin d → ℝ,
      ∃ s ∈ S, ∀ i j, ‖(((s:ℝ)^(j.val+1) * A i j : ℝ) : T)‖ < ε

theorem alweiss_monomial_to_ordinary (input : AlweissMonomialInput) : AlweissInput := by
  obtain ⟨r,S,c,hpos,hc,hrec⟩ := input
  refine ⟨r,S,c,hpos,hc,fun k d ε hε A => ?_⟩
  by_cases h : d = 0
  · subst d
    obtain ⟨s,hs,_⟩ := hrec 1 1 ε hε (fun _ _ => 0)
    exact ⟨s,hs,fun _ => by simpa using hε⟩
  have hd : 0 < (d:ℝ) := by positivity
  obtain ⟨s,hs,hsmall⟩ := hrec k d (ε/d) (div_pos hε hd) A
  refine ⟨s,hs,fun i => ?_⟩
  change ‖(QuotientAddGroup.mk' _) (∑ j, (s:ℝ)^(j.val+1) * A i j)‖ < ε
  rw [map_sum]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ < ∑ j : Fin d, ε/(d:ℝ) := Finset.sum_lt_sum_of_nonempty
      ⟨⟨0,Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩ (fun j _ => hsmall i j)
    _ = ε := by simp [ne_of_gt hd, mul_div_cancel₀]

theorem continuous_phase {k d : ℕ} (s : ℕ) (i : Fin k) :
    Continuous (fun A : Fin k → Fin d → T => phase s A i) := by
  unfold phase
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_apply i)).nsmul _

theorem coe_phase {d : ℕ} (s : ℕ) (A : Fin d → ℝ) :
    ((∑ j, (s:ℝ)^(j.val+1) * A j : ℝ) : T) =
      ∑ j, s^(j.val+1) • (A j : T) := by
  change (QuotientAddGroup.mk' _) (∑ j, (s:ℝ)^(j.val+1) * A j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [QuotientAddGroup.mk'_apply]
  rw [← AddCircle.coe_nsmul]
  simp [nsmul_eq_mul]

theorem finite_subcover (S : Set ℕ) (k d : ℕ) (ε : ℝ)
    (h : ∀ A : Fin k → Fin d → ℝ,
      ∃ s ∈ S, ∀ i, ‖((∑ j, (s:ℝ)^(j.val+1) * A i j : ℝ) : T)‖ < ε) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ s ∈ F, s ∈ S) ∧
      ∀ A : Fin k → Fin d → T, ∃ s ∈ F, ∀ i, ‖phase s A i‖ < ε := by
  classical
  let U (s : S) : Set (Fin k → Fin d → T) := {A | ∀ i, ‖phase s.val A i‖ < ε}
  have ho (s : S) : IsOpen (U s) := by
    change IsOpen {A | ∀ i, ‖phase s.val A i‖ < ε}
    rw [show {A : Fin k → Fin d → T | ∀ i, ‖phase s.val A i‖ < ε} =
        ⋂ i : Fin k, {A | ‖phase s.val A i‖ < ε} by ext A; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_phase _ _).norm continuous_const
  have hc : Set.univ ⊆ ⋃ s, U s := by
    intro A _
    have q (i : Fin k) (j : Fin d) : ∃ z : ℝ, (z:T) = A i j :=
      QuotientAddGroup.mk'_surjective _ _
    choose R hR using q
    obtain ⟨s,hs,hRs⟩ := h R
    apply Set.mem_iUnion.mpr
    refine ⟨⟨s,hs⟩,fun i => ?_⟩
    simpa only [coe_phase,hR,phase] using hRs i
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let F := t.image Subtype.val
  have hF (A : Fin k → Fin d → T) : ∃ s ∈ F, ∀ i, ‖phase s A i‖ < ε := by
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ A))
    obtain ⟨hst,hAs⟩ := Set.mem_iUnion.mp hs
    exact ⟨s.val,Finset.mem_image.mpr ⟨s,hst,rfl⟩,hAs⟩
  obtain ⟨s,hs,_⟩ := hF (fun _ _ => 0)
  refine ⟨F,⟨s,hs⟩,?_,hF⟩
  intro s hs
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
  exact x.property

def Colorable (C N : ℕ) (F : Finset ℕ) : Prop :=
  ∃ c : ZMod N → Fin C, ∀ s ∈ F, ∀ x : ZMod N,
    ¬ (c x = c (x+(s:ZMod N)) ∧ c x = c (x+(2*s:ℕ)))

private def bit (N a : ℕ) : Fin 2 := if 2*a < N then 0 else 1

theorem wrap_coloring {r N D : ℕ} (F : Finset ℕ) (c : ℕ → Fin r)
    (hN : 4*D < N) (hD : ∀ s ∈ F, s ≤ D)
    (hc : ∀ s ∈ F, ∀ x : ℕ, 0 < x → ¬ (c x = c (x+s) ∧ c x = c (x+2*s))) :
    Colorable (2*r) N F := by
  letI : NeZero N := ⟨by omega⟩
  let f (x : ZMod N) := (c (x.val+1), bit N x.val)
  let e : Fin r × Fin 2 ≃ Fin (2*r) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))
  refine ⟨fun x => e (f x), ?_⟩
  intro s hs x hx
  have eq₁ := e.injective hx.1
  have eq₂ := e.injective hx.2
  have hxb := ZMod.val_lt x
  have hsb := hD s hs
  have h1 : (x+(s:ZMod N)).val=(x.val+s)%N := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
    simp only [ZMod.natCast_zmod_val]
  have h2 : (x+(2*s:ℕ)).val=(x.val+2*s)%N := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
    simp only [ZMod.natCast_zmod_val]
  by_cases hn : x.val+2*s < N
  · have hn' : x.val+s < N := by omega
    rw [Nat.mod_eq_of_lt hn'] at h1
    rw [Nat.mod_eq_of_lt hn] at h2
    have e₁ := congrArg Prod.fst eq₁
    have e₂ := congrArg Prod.fst eq₂
    dsimp [f] at e₁ e₂
    rw [h1,show x.val+s+1=x.val+1+s by omega] at e₁
    rw [h2,show x.val+2*s+1=x.val+1+2*s by omega] at e₂
    exact hc s hs _ (by omega) ⟨e₁,e₂⟩
  · rw [Nat.mod_eq_sub_mod (show N ≤ x.val+2*s by omega),
        Nat.mod_eq_of_lt (show x.val+2*s-N<N by omega)] at h2
    have b₁ : ¬ 2*x.val<N := by omega
    have b₂ : 2*(x.val+2*s-N)<N := by omega
    have e₂ := congrArg Prod.snd eq₂
    dsimp [f] at e₂
    rw [h2] at e₂
    simp [bit,b₁,b₂] at e₂
noncomputable def intPhase (N : ℕ) : ℤ →+ T where
  toFun x := (((x:ℝ)/N : ℝ) : T)
  map_zero' := by simp
  map_add' x y := by rw [Int.cast_add,add_div,AddCircle.coe_add]

noncomputable def normLift (N : ℕ) (hN : 0 < N) : ZMod N →+ T :=
  ZMod.lift N ⟨intPhase N, by
    change (((((N:ℕ):ℤ):ℝ)/(N:ℝ) : ℝ) : T) = 0
    rw [Int.cast_natCast, div_self (by positivity : (N:ℝ) ≠ 0)]
    exact AddCircle.coe_period (1:ℝ)⟩

theorem normLift_spec (N : ℕ) (hN : 0 < N) (z : ZMod N) :
    normLift N hN z = (((z.val:ℝ)/N : ℝ) : T) := by
  letI : NeZero N := ⟨hN.ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast]
  rw [normLift,ZMod.lift_coe]
  change (((((z.val:ℕ):ℤ):ℝ)/N : ℝ) : T) = _
  rw [Int.cast_natCast]

noncomputable def normalized (N : ℕ) (z : ZMod N) : T :=
  (((z.val:ℝ)/N : ℝ) : T)

theorem zero_const_eval {N d : ℕ} (P : Polynomial (ZMod N)) (hP : P.natDegree ≤ d)
    (h0 : P.coeff 0 = 0) (x : ZMod N) :
    P.eval x = ∑ j : Fin d, P.coeff (j.val+1) * x^(j.val+1) := by
  rw [Polynomial.eval_eq_sum_range' (n := d+1) (by omega) x, Finset.sum_range_succ']
  simp only [h0, zero_mul, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]

theorem normalized_eval {N d : ℕ} (hN : 0 < N) (s : ℕ)
    (P : Polynomial (ZMod N)) (hP : P.natDegree ≤ d) (h0 : P.coeff 0 = 0) :
    normalized N (P.eval (s:ZMod N)) =
      ∑ j : Fin d, s^(j.val+1) • normalized N (P.coeff (j.val+1)) := by
  simp only [normalized, ← normLift_spec N hN]
  rw [zero_const_eval P hP h0, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.cast_pow, mul_comm]
  simp only [← nsmul_eq_mul, map_nsmul]

def Recurrent (N k d : ℕ) (ε : ℝ) (F : Finset ℕ) : Prop :=
  ∀ P : Fin k → Polynomial (ZMod N),
    (∀ i, (P i).natDegree ≤ d) → (∀ i, (P i).coeff 0 = 0) →
    ∃ s ∈ F, ∀ i, ‖normalized N ((P i).eval (s : ZMod N))‖ < ε

def StepsDistinct (N : ℕ) (F : Finset ℕ) : Prop :=
  ∀ s ∈ F, ∀ x : ZMod N,
    x ≠ x+(s:ZMod N) ∧ x ≠ x+(2*s:ℕ) ∧ x+(s:ZMod N) ≠ x+(2*s:ℕ)

theorem distinct_vertices {F : Finset ℕ} {N D : ℕ} (hN : 4*D < N)
    (hF : ∀ s ∈ F, 0 < s ∧ s ≤ D) : StepsDistinct N F := by
  intro s hs x
  obtain ⟨hp,hl⟩ := hF s hs
  have h1 : (s:ZMod N).val=s := ZMod.val_natCast_of_lt (by omega)
  have h2 : ((2*s:ℕ):ZMod N).val=2*s := ZMod.val_natCast_of_lt (by omega)
  refine ⟨?_,?_,?_⟩
  · intro he
    have hh : x+0 = x+(s:ZMod N) := by simpa only [add_zero] using he
    have h := congrArg ZMod.val (add_left_cancel hh)
    rw [ZMod.val_zero,h1] at h
    omega
  · intro he
    have hh : x+0 = x+(2*s:ℕ) := by simpa only [add_zero] using he
    have h := congrArg ZMod.val (add_left_cancel hh)
    rw [ZMod.val_zero,h2] at h
    omega
  · intro he
    have h := congrArg ZMod.val (add_left_cancel he)
    rw [h1,h2] at h
    omega

def CyclicTransfer : Prop :=
  ∃ C : ℕ, ∀ (k d : ℕ) (ε : ℝ), 0 < ε →
    ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ s ∈ F, 0<s) ∧
      ∀ N : ℕ, 4*F.max' hF < N → Colorable C N F ∧ StepsDistinct N F ∧ Recurrent N k d ε F

theorem alweiss_cyclic_transfer (external : AlweissInput) : CyclicTransfer := by
  obtain ⟨r,S,c,hpos,hc,hrec⟩ := external
  refine ⟨2*r,fun k d ε hε => ?_⟩
  obtain ⟨F,hF,hsub,hcover⟩ := finite_subcover S k d ε (hrec k d ε hε)
  refine ⟨F,hF,fun s hs => hpos s (hsub s hs),fun N hN => ?_⟩
  refine ⟨wrap_coloring F c hN (fun s hs => Finset.le_max' F s hs)
    (fun s hs => hc s (hsub s hs)),
    distinct_vertices hN (fun s hs => ⟨hpos s (hsub s hs),Finset.le_max' F s hs⟩),?_⟩
  intro P hP h0
  obtain ⟨s,hs,hsmall⟩ := hcover fun i j => normalized N ((P i).coeff (j.val+1))
  exact ⟨s,hs,fun i => by rw [normalized_eval (by omega) _ _ (hP i) (h0 i)]; exact hsmall i⟩

theorem integer_representative {N : ℕ} (hN : 0 < N) (v : ℤ) :
    normalized N (v : ZMod N) = ((((v:ℝ)/N):ℝ):T) := by
  rw [normalized, ← normLift_spec N hN, normLift, ZMod.lift_coe]
  rfl

theorem increasing_primes_above (b : ℕ → ℕ) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ n, b n < p n ∧ 2 < p n ∧ (p n).Prime := by
  classical
  have h (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
    obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨p,by omega,hq⟩
  choose q hq hprime using h
  let p : ℕ → ℕ :=
    Nat.rec (q (max 2 (b 0))) (fun n pn => q (max pn (max 2 (b (n+1)))))
  have increase (n : ℕ) : p n < p (n+1) :=
    (le_max_left _ _).trans_lt (hq _)
  refine ⟨p,strictMono_nat_of_lt_succ increase,?_⟩
  intro n
  cases n with
  | zero =>
    exact ⟨(le_max_right _ _).trans_lt (hq _), (le_max_left _ _).trans_lt (hq _), hprime _⟩
  | succ n =>
    have h' := hq (max (p n) (max 2 (b (n+1))))
    exact ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt h',
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h',hprime _⟩

/-- Refutation of Alweiss Question 3.3. The generating sets are the reductions
of the finite positive sets F n; every corresponding three-edge is genuine.
For each proposed K, one prime defeats every K-tuple of quadratics, even
with the stronger strict inequality less than 1/K at a common step. -/
theorem alweiss_Q3_3_refuted (external : AlweissInput) :
    ∃ (C : ℕ) (p : ℕ → ℕ) (F : ℕ → Finset ℕ),
      StrictMono p ∧ (∀ n, 2 < p n ∧ (p n).Prime ∧ (F n).Nonempty ∧
        Colorable C (p n) (F n) ∧ StepsDistinct (p n) (F n)) ∧
      ∀ K : ℕ, 0<K → ∃ n, Recurrent (p n) K 2 (1/(K:ℝ)) (F n) := by
  classical
  obtain ⟨C,hC⟩ := alweiss_cyclic_transfer external
  have h (n : ℕ) := hC (n+1) 2 (1/((n+1:ℕ):ℝ)) (by positivity)
  choose F hF hpos hmod using h
  obtain ⟨p,hmono,hp⟩ := increasing_primes_above (fun n => 4*(F n).max' (hF n))
  refine ⟨C,p,F,hmono,fun n => ?_,?_⟩
  · have H := hmod n (p n) (hp n).1
    exact ⟨(hp n).2.1,(hp n).2.2,hF n,H.1,H.2.1⟩
  · intro K hK
    refine ⟨K-1,?_⟩
    have H := (hmod (K-1) (p (K-1)) (hp (K-1)).1).2.2
    simpa only [show K-1+1=K by omega] using H

theorem alweiss_Q3_3_from_monomial_input (external : AlweissMonomialInput) :
    ∃ (C : ℕ) (p : ℕ → ℕ) (F : ℕ → Finset ℕ),
      StrictMono p ∧ (∀ n, 2 < p n ∧ (p n).Prime ∧ (F n).Nonempty ∧
        Colorable C (p n) (F n) ∧ StepsDistinct (p n) (F n)) ∧
      ∀ K : ℕ, 0<K → ∃ n, Recurrent (p n) K 2 (1/(K:ℝ)) (F n) :=
  alweiss_Q3_3_refuted (alweiss_monomial_to_ordinary external)

/-- The exact proposed covering by K quadratic norm obstructions cannot
hold uniformly. A generating set is written through its finite lifts F n. -/
theorem no_uniform_quadratic_cover (external : AlweissMonomialInput) :
    ∃ (C : ℕ) (p : ℕ → ℕ) (F : ℕ → Finset ℕ),
      StrictMono p ∧
      (∀ n, 2 < p n ∧ (p n).Prime ∧ (F n).Nonempty ∧ Colorable C (p n) (F n) ∧
        StepsDistinct (p n) (F n)) ∧
      ¬ ∃ K : ℕ, 0<K ∧ ∀ n, ∃ P : Fin K → Polynomial (ZMod (p n)),
        (∀ i, (P i).natDegree ≤ 2 ∧ (P i).eval 0 = 0) ∧
        ∀ s ∈ F n, ∃ i, 1/(K:ℝ) < ‖normalized (p n) ((P i).eval (s:ZMod (p n)))‖ := by
  obtain ⟨C,p,F,hmono,hp,hgap⟩ := alweiss_Q3_3_from_monomial_input external
  refine ⟨C,p,F,hmono,hp,?_⟩
  rintro ⟨K,hK,hcover⟩
  obtain ⟨n,hn⟩ := hgap K hK
  obtain ⟨P,hP,hbound⟩ := hcover n
  obtain ⟨s,hs,hsmall⟩ := hn P (fun i => (hP i).1)
    (fun i => ((P i).coeff_zero_eq_eval_zero).trans (hP i).2)
  obtain ⟨i,hi⟩ := hbound s hs
  exact (not_lt_of_ge (hsmall i).le) hi

end OSP.AlweissCyclic

#print axioms OSP.AlweissCyclic.alweiss_cyclic_transfer
#print axioms OSP.AlweissCyclic.alweiss_Q3_3_refuted
#print axioms OSP.AlweissCyclic.alweiss_Q3_3_from_monomial_input
#print axioms OSP.AlweissCyclic.no_uniform_quadratic_cover
