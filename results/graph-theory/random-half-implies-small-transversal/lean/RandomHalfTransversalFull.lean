import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OSP.RandomHalf
open scoped BigOperators
open Finset
noncomputable section

structure Graph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ ⦃x y⦄, Adj x y → Adj y x
  loopless : ∀ x, ¬ Adj x x

def Indep {V} (G : Graph V) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

def candidates {V} (G : Graph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (Indep G)

def alpha {V} (G : Graph V) (S : Finset V) : ℕ := (candidates G S).sup Finset.card

theorem mem_candidate {V} (G : Graph V) (S I : Finset V) :
    I ∈ candidates G S ↔ I ⊆ S ∧ Indep G I := by
  classical
  simp [candidates]

theorem alpha_spec {V} (G : Graph V) (S : Finset V) :
    ∃ I : Finset V, I ⊆ S ∧ Indep G I ∧ I.card = alpha G S := by
  have h : (candidates G S).Nonempty :=
    ⟨∅,(mem_candidate _ _ _).mpr ⟨Finset.empty_subset _,by simp [Indep]⟩⟩
  obtain ⟨I,hI,he⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  obtain ⟨hS,hind⟩ := (mem_candidate _ _ _).mp hI
  exact ⟨I,hS,hind,he.symm⟩

theorem card_le_alpha {V} (G : Graph V) {S I : Finset V} (hS : I ⊆ S) (hI : Indep G I) :
    I.card ≤ alpha G S :=
  Finset.le_sup ((mem_candidate _ _ _).mpr ⟨hS,hI⟩)

theorem alpha_le_card {V} (G : Graph V) (S : Finset V) : alpha G S ≤ S.card := by
  obtain ⟨I,hS,_,h⟩ := alpha_spec G S
  rw [← h]
  exact Finset.card_le_card hS

theorem alpha_mono {V} (G : Graph V) {A B : Finset V} (h : A ⊆ B) :
    alpha G A ≤ alpha G B := by
  obtain ⟨I,hI,hi,he⟩ := alpha_spec G A
  rw [←he]
  exact card_le_alpha G (hI.trans h) hi

def blowup {V} (G : Graph V) (r : ℕ) : Graph (V × Fin r) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1=y.1 ∧ x.2≠y.2)
  symm := fun {_ _} h => h.elim (fun h => Or.inl (G.symm h))
    (fun h => Or.inr ⟨h.1.symm,Ne.symm h.2⟩)
  loopless := fun x h => h.elim (G.loopless x.1) (fun h => h.2 rfl)

def present {V} {r : ℕ} (W : Finset (V×Fin r)) : Finset V := by
  classical
  exact W.image Prod.fst

theorem alpha_blowup {V} {r : ℕ} (G : Graph V) (W : Finset (V×Fin r)) :
    alpha (blowup G r) W = alpha G (present W) := by
  classical
  apply le_antisymm
  · obtain ⟨I,hIW,hI,hc⟩ := alpha_spec (blowup G r) W
    have inj : Set.InjOn Prod.fst (I : Set (V×Fin r)) := by
      intro x hx y hy hxy
      have hh := hI x hx y hy
      have hs : x.2=y.2 := by
        by_contra hneq
        exact hh (Or.inr ⟨hxy,hneq⟩)
      exact Prod.ext hxy hs
    rw [← hc, ← Finset.card_image_iff.mpr inj]
    apply card_le_alpha G (Finset.image_subset_image hIW)
    intro x hx y hy hadj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact hI a ha b hb (Or.inl hadj)
  · obtain ⟨I,hIW,hI,hc⟩ := alpha_spec G (present W)
    have sel (v : I) : ∃ z ∈ W, z.1 = v.val := Finset.mem_image.mp (hIW v.property)
    choose f hf hf' using sel
    have inj : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      rw [←hf' x,←hf' y,h]
    rw [←hc,← Finset.card_attach,← Finset.card_image_of_injective I.attach inj]
    apply card_le_alpha (blowup G r)
    · intro v hv
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
      exact hf x
    · intro x hx y hy hadj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      rcases hadj with hadj|⟨he,hn⟩
      · exact hI _ a.property _ b.property (by simpa [hf'] using hadj)
      · have hab : a=b := Subtype.ext (by simpa [hf'] using he)
        exact hn (by rw [hab])

def fullAlpha {V} [Fintype V] (G : Graph V) := alpha G univ

theorem full_alpha_blowup {V} [Fintype V] (G : Graph V) (r : ℕ) (hr : 0<r) :
    fullAlpha (blowup G r) = fullAlpha G := by
  classical
  unfold fullAlpha
  rw [alpha_blowup]
  congr 1
  ext v
  exact ⟨fun _ => mem_univ _,fun _ => Finset.mem_image.mpr ⟨(v,⟨0,hr⟩), mem_univ _,rfl⟩⟩

def transversal {V} [Fintype V] (G : Graph V) (D : Finset V) : Prop :=
  ∀ I : Finset V, Indep G I → I.card=fullAlpha G → ∃ v ∈ I, v ∈ D

theorem exists_transversal {V} [Fintype V] (G : Graph V) (h : 0<fullAlpha G) :
    ∃ k : ℕ, ∃ D : Finset V, transversal G D ∧ D.card=k := by
  refine ⟨Fintype.card V,univ,?_,Finset.card_univ⟩
  intro I hI hc
  have hI' : 0 < I.card := hc.symm ▸ h
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hI'
  exact ⟨v,hv,mem_univ _⟩

def hitting {V} [Fintype V] (G : Graph V) (h : 0<fullAlpha G) : ℕ := by
  classical
  exact Nat.find (exists_transversal G h)

theorem hitting_le {V} [Fintype V] (G : Graph V) (h : 0<fullAlpha G)
    (D : Finset V) (hD : transversal G D) : hitting G h ≤ D.card := by
  classical
  exact Nat.find_min' (exists_transversal G h) ⟨D,hD,rfl⟩

def deletedAlpha {V} [Fintype V] [DecidableEq V] (G : Graph V) (D : Finset V) : ℕ :=
  alpha G (univ \ D)

theorem no_drop_if_small {V} [Fintype V] [DecidableEq V] (G : Graph V) (h : 0<fullAlpha G)
    (D : Finset V) (hD : D.card < hitting G h) : deletedAlpha G D = fullAlpha G := by
  classical
  have n : ¬transversal G D := fun h' => (not_le_of_gt hD) (hitting_le G h D h')
  simp only [transversal,not_forall,not_exists] at n
  obtain ⟨I,hI,hc,hm⟩ := n
  unfold deletedAlpha fullAlpha
  apply le_antisymm (alpha_mono G (Finset.sdiff_subset))
  change I.card = alpha G univ at hc
  rw [←hc]
  exact card_le_alpha G (fun k hk => mem_sdiff.mpr ⟨mem_univ _,fun hD' => hm k ⟨hk,hD'⟩⟩) hI

def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card Ω : ℝ)

def event {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℝ := by
  classical
  exact avg (fun ω => if p ω then 1 else 0)

theorem event_le_one {Ω : Type} [Fintype Ω] (p : Ω → Prop) :
    event p ≤ 1 := by
  classical
  by_cases h : Fintype.card Ω = 0
  · simp [event,avg,h]
  · unfold event avg
    have hc : 0 < (Fintype.card Ω : ℝ) := by positivity
    apply (div_le_one hc).2
    calc
      _ ≤ ∑ _ : Ω, (1:ℝ) := Finset.sum_le_sum (fun ω _ => by split <;> norm_num)
      _ = _ := by simp

theorem avg_congr_equiv {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ] (e : Ω ≃ Ψ) (f : Ψ → ℝ) :
    avg (fun w => f (e w)) = avg f := by
  rw [avg,avg,Equiv.sum_comp,Fintype.card_congr e]

theorem avg_const_sub {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun ω => c-f ω) = c-avg f := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  unfold avg
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_div,
    mul_comm (Fintype.card Ω:ℝ),mul_div_cancel_right₀ _ h]

def blocks {V : Type} [Fintype V] (r : ℕ) : Finset (V×Fin r) ≃ (V → Finset (Fin r)) := by
  classical
  refine
    { toFun := fun W v => univ.filter (fun j => (v,j)∈W)
      invFun := fun a => univ.filter (fun p => p.2∈a p.1)
      left_inv := ?_
      right_inv := ?_ }
  · intro W; ext ⟨v,j⟩; simp
  · intro a; funext v; ext j; simp

def missing {V : Type} [Fintype V] {Ω : Type} (z : Ω) (w : V → Ω) : Finset V := by
  classical
  exact univ.filter (fun v => w v=z)

theorem present_eq_delete {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (w : V → Finset (Fin r)) :
    present ((blocks r).symm w) = univ \ missing ∅ w := by
  classical
  ext v
  simp only [present,Finset.mem_image,Prod.exists,blocks,Equiv.coe_fn_symm_mk,mem_filter,
    mem_univ,true_and,mem_sdiff,missing]
  constructor
  · rintro ⟨x,y,hy,rfl⟩
    exact Finset.nonempty_iff_ne_empty.mp ⟨y,hy⟩
  · intro hv
    obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr hv
    exact ⟨v,y,hy,rfl⟩

def meanHalf {V : Type} [Fintype V] (G : Graph V) : ℝ := avg (fun W : Finset V => (alpha G W:ℝ))

/-- AFKK 2023 Conjecture 2.9: the uniform law on all subsets is independent
probability-half retention; only the stated density interval is used. -/
def AFKK : Prop :=
  ∃ ε : ℝ → ℝ,
    (∀ x, 0<x → x<1/2 → 0<ε x ∧ ε x<1/2) ∧
    (∀ x y, 0<x → x≤y → y<1/2 → ε x≤ε y) ∧
    ∀ (V : Type) [Fintype V] (G : Graph V) (ρ : ℝ),
      ρ = (fullAlpha G : ℝ)/(Fintype.card V:ℝ) → 0<ρ → ρ<1/2 →
      (Fintype.card V:ℝ)*ε ρ ≤ (fullAlpha G:ℝ) - meanHalf G

/-- Hoeffding 1963 (independent [0,1]-valued variables), instantiated to
indicators of a distinguished outcome in a uniform finite product space. -/
def HoeffdingProduct : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [Fintype Ω] (z : Ω) (h : ℝ),
    0 < Fintype.card V → (Fintype.card V:ℝ)/(Fintype.card Ω:ℝ) < h →
    event (fun w : V → Ω => h ≤ ((missing z w).card:ℝ)) ≤
      Real.exp (-2*(h-(Fintype.card V:ℝ)/(Fintype.card Ω:ℝ))^2/(Fintype.card V:ℝ))

theorem exact_drop_expectation {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) (r : ℕ) :
    meanHalf (blowup G r) = avg (fun w : V → Finset (Fin r) =>
      (deletedAlpha G (missing ∅ w):ℝ)) := by
  unfold meanHalf
  rw [← avg_congr_equiv (blocks r).symm]
  congr 1
  funext w
  rw [alpha_blowup,present_eq_delete]
  rfl

theorem expected_drop_upper {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) (r : ℕ)
    (h : 0<fullAlpha G) :
    (fullAlpha G:ℝ) - meanHalf (blowup G r) ≤
      (Fintype.card V:ℝ) *
        event (fun w : V → Finset (Fin r) => (hitting G h : ℝ) ≤ ((missing ∅ w).card:ℝ)) := by
  classical
  rw [exact_drop_expectation,← avg_const_sub]
  unfold event avg
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro w _
  split
  · have h' := alpha_le_card G univ
    have e : (fullAlpha G:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast h'
    have hz : 0 ≤ (deletedAlpha G (missing (∅ : Finset (Fin r)) w):ℝ) := Nat.cast_nonneg _
    linarith
  · rename_i hn
    have hh : (missing (∅ : Finset (Fin r)) w).card < hitting G h := by exact_mod_cast lt_of_not_ge hn
    rw [no_drop_if_small G h _ hh]
    simp

def AdmissibleEps (ε : ℝ → ℝ) : Prop :=
  (∀ x, 0<x → x<1/2 → 0<ε x ∧ ε x<1/2) ∧
  (∀ x y, 0<x → x≤y → y<1/2 → ε x≤ε y) ∧
  ∀ (V : Type) [Fintype V] (G : Graph V) (ρ : ℝ),
    ρ = (fullAlpha G : ℝ)/(Fintype.card V:ℝ) → 0<ρ → ρ<1/2 →
    (Fintype.card V:ℝ)*ε ρ ≤ (fullAlpha G:ℝ) - meanHalf G

theorem afkk_exact : AFKK ↔ ∃ ε, AdmissibleEps ε := Iff.rfl

theorem finite_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (hA : 0<fullAlpha G) {c : ℝ} (hc : 0<c)
    (hden : c*(Fintype.card V:ℝ) ≤ fullAlpha G)
    (r : ℕ) (hr : 3≤r) (ε : ℝ → ℝ) (af : AdmissibleEps ε) (hoeff : HoeffdingProduct) :
  let n : ℝ := Fintype.card V
  let δ := (r:ℝ)*ε (c/r)
  0 < δ ∧ δ ≤ 1 ∧ (hitting G hA:ℝ) ≤ n/((2:ℝ)^r) + √(n/2 * Real.log (1/δ)) := by
  dsimp only
  let n : ℝ := Fintype.card V
  let ρ := (fullAlpha G:ℝ)/(r*n)
  let δ := (r:ℝ)*ε (c/r)
  have hAn := alpha_le_card G univ
  have hnN : 0 < Fintype.card V := by simpa using hA.trans_le hAn
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hnN
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ)<r := by linarith
  have hρ : 0 < ρ := div_pos (by exact_mod_cast hA) (mul_pos hr0 hn)
  have hρ2 : ρ < 1/2 := by
    have e : (fullAlpha G:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hAn
    exact (div_lt_iff₀ (mul_pos hr0 hn)).mpr (by nlinarith)
  have hcρ : c/r ≤ ρ := by
    dsimp only [ρ]
    rw [div_mul_eq_div_div_swap]
    exact (div_le_div_iff_of_pos_right hr0).mpr ((le_div_iff₀ hn).mpr hden)
  have hc0 : 0 < c/(r:ℝ) := div_pos hc hr0
  have hδ0 : 0 < δ := mul_pos hr0 ((af.1 _ hc0 (hcρ.trans_lt hρ2)).1)
  have hsize : (Fintype.card (V×Fin r):ℝ) = (r:ℝ)*n := by
    simp [Fintype.card_prod,n,mul_comm]
  have hf : (r:ℝ)*n*ε ρ ≤ (fullAlpha G:ℝ) - meanHalf (blowup G r) := by
    have hh := af.2.2 (V×Fin r) (blowup G r) ρ
    rw [full_alpha_blowup G r (by omega),hsize] at hh
    exact hh rfl hρ hρ2
  have hleft : n*δ ≤ (fullAlpha G:ℝ)-meanHalf (blowup G r) := by
    calc
      _ = ((r:ℝ)*n) * ε (c/r) := by dsimp [δ]; ring
      _ ≤ ((r:ℝ)*n) * ε ρ := mul_le_mul_of_nonneg_left (af.2.1 _ _ hc0 hcρ hρ2) (mul_nonneg hr0.le hn.le)
      _ ≤ _ := hf
  have he := expected_drop_upper G r hA
  let h : ℝ := hitting G hA
  let P := event (fun w : V → Finset (Fin r) => h ≤ ((missing ∅ w).card:ℝ))
  have hdP : δ ≤ P := (mul_le_mul_iff_of_pos_left hn).mp (hleft.trans he)
  have hδ1 : δ≤1 := hdP.trans (event_le_one _)
  have hL : 0≤Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ0).mpr (by simpa using hδ1))
  refine ⟨hδ0,hδ1,?_⟩
  let m := n/(2:ℝ)^r
  change h ≤ m + √(n/2*Real.log (1/δ))
  by_cases hm : m<h
  · have hout := hoeff V (Finset (Fin r)) ∅ h hnN
    have eqCard : (Fintype.card (Finset (Fin r)):ℝ) = (2:ℝ)^r := by simp [Fintype.card_finset]
    rw [eqCard] at hout
    have htail : δ ≤ Real.exp (-2*(h-m)^2/n) := hdP.trans (hout hm)
    have hlog := Real.log_le_log hδ0 htail
    rw [Real.log_exp] at hlog
    have heq : Real.log (1/δ) = -Real.log δ := by rw [Real.log_div one_ne_zero hδ0.ne',Real.log_one,zero_sub]
    have hs : (h-m)^2 ≤ n/2*Real.log (1/δ) := by
      rw [heq]
      have he := (le_div_iff₀ hn).mp hlog
      nlinarith
    have bh := (Real.le_sqrt (sub_nonneg.mpr hm.le) (mul_nonneg (by positivity) hL)).mpr hs
    linarith
  · linarith [Real.sqrt_nonneg (n/2*Real.log (1/δ))]

theorem hitting_attained {V : Type} [Fintype V] (G : Graph V) (h : 0<fullAlpha G) :
    ∃ D : Finset V, transversal G D ∧ D.card=hitting G h := by
  classical
  exact Nat.find_spec (exists_transversal G h)

def UniformSmallTransversals : Prop :=
  ∀ c : ℝ, 0<c → ∀ η : ℝ, 0<η → ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (G : Graph V), N≤Fintype.card V →
      c*(Fintype.card V:ℝ)≤fullAlpha G →
      ∃ D : Finset V, transversal G D ∧ (D.card:ℝ)≤η*(Fintype.card V:ℝ)

/-- Full uniform little-o conclusion, for arbitrary finite simple graphs.
No estimate for epsilon(c/r) as r increases is needed. -/
theorem random_half_implies_small_transversals (afkk : AFKK) (hoeff : HoeffdingProduct) :
    UniformSmallTransversals := by
  classical
  obtain ⟨ε,af⟩ := afkk_exact.mp afkk
  intro c hc η hη
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one (show 0<η/2 by positivity)
    (show (1/2:ℝ)<1 by norm_num)
  let r := s+3
  have hr : 3≤r := by dsimp [r]; omega
  have hp : (1/2:ℝ)^r < η/2 := by
    dsimp [r]
    rw [pow_add]
    have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ)^3≤1 by norm_num)
      (show 0≤(1/2:ℝ)^s by positivity)
    linarith
  let L := Real.log (1/((r:ℝ)*ε (c/r)))
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L/η^2)
  refine ⟨N+1,?_⟩
  intro V _ G hV hden
  let n : ℝ := Fintype.card V
  have hnN : 0 < Fintype.card V := by omega
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hnN
  have ha : 0 < fullAlpha G := by exact_mod_cast ((mul_pos hc hn).trans_le hden)
  obtain ⟨hd0,hd1,hb⟩ := finite_bound G ha hc hden r hr ε af hoeff
  have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ hd0).mpr (by simpa using hd1))
  have hNr : (N:ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast (show N≤Fintype.card V by omega)
  have hcut := (div_le_iff₀ (sq_pos_of_pos hη)).mp (hN.le.trans hNr)
  have hsqrt : √(n/2*L) ≤ η*n/2 := by
    have hh : n/2*L ≤ (η*n/2)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcut hn.le]
    have hnon : 0≤η*n/2 := by positivity
    by_contra! h
    have hprod := mul_self_lt_mul_self hnon h
    rw [←pow_two,←pow_two,Real.sq_sqrt (mul_nonneg (by positivity) hL)] at hprod
    exact (not_lt_of_ge hh) hprod
  have hmean : n/(2:ℝ)^r ≤ η*n/2 := by
    rw [div_eq_mul_inv,← inv_pow,← one_div]
    nlinarith [mul_le_mul_of_nonneg_left hp.le hn.le]
  have hhit : (hitting G ha:ℝ)≤η*n := by
    change (hitting G ha:ℝ) ≤ n/(2:ℝ)^r + √(n/2*L) at hb
    linarith
  obtain ⟨D,hD,hd⟩ := hitting_attained G ha
  refine ⟨D,hD,?_⟩
  rw [hd]
  exact hhit

theorem avg_independent_product {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    (f : V → Ω → ℝ) :
    avg (fun w : V → Ω => ∏ i, f i (w i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [← Fintype.prod_sum,Finset.prod_div_distrib,Fintype.card_fun]
  simp [Finset.prod_const]

/-- Product Bernoulli law, in the stronger form of the mass of each exact
deleted mask (not just the cardinality). For Ω = the subsets of Fin r, the
probability of the distinguished empty subset is exactly 1/2^r. -/
theorem exact_mask_law {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    (z : Ω) (D : Finset V) :
    event (fun w : V → Ω => missing z w = D) =
      ∏ v : V, if v∈D then (1/(Fintype.card Ω:ℝ)) else 1-1/(Fintype.card Ω:ℝ) := by
  classical
  let f (v : V) (a : Ω) : ℝ := if (a=z ↔ v∈D) then 1 else 0
  have shape (w : V → Ω) : missing z w = D ↔ ∀ v, ((w v=z) ↔ v∈D) := by
    constructor
    · intro h v
      simpa [missing] using (Finset.ext_iff.mp h v)
    · intro h
      ext v
      simpa [missing] using h v
  have product (w : V → Ω) :
      (if missing z w=D then (1:ℝ) else 0) = ∏ v, f v (w v) := by
    by_cases h : missing z w = D
    · rw [if_pos h]
      have eq (v : V) : f v (w v)=1 := if_pos ((shape w).mp h v)
      simp [eq]
    · rw [if_neg h]
      obtain ⟨v,hv⟩ := not_forall.mp (fun E => h ((shape w).mpr E))
      exact (Finset.prod_eq_zero (mem_univ v) (show f v (w v)=0 from if_neg hv)).symm
  have hΩ : 0 < (Fintype.card Ω:ℝ) := by
    have : Nonempty Ω := ⟨z⟩
    positivity
  have heq : event (fun w : V → Ω => missing z w=D) =
      avg (fun w : V → Ω => ∏ v, f v (w v)) := by
    unfold event
    apply congrArg avg
    funext w
    have hp := product w
    by_cases h : missing z w=D
    · rw [if_pos h] at hp ⊢
      exact hp
    · rw [if_neg h] at hp ⊢
      exact hp
  rw [heq,avg_independent_product]
  apply Finset.prod_congr rfl
  intro v _
  unfold avg
  by_cases hv : v∈D
  · rw [if_pos hv]
    simp only [f,hv,iff_true,Finset.sum_boole]
    rw [show (univ.filter (fun a : Ω => a=z)) = {z} by ext a; simp]; simp
  · rw [if_neg hv]
    simp only [f,hv,iff_false,Finset.sum_boole]
    rw [Finset.filter_ne',Finset.card_erase_of_mem (mem_univ z),Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨z⟩),Nat.cast_one,sub_div,div_self hΩ.ne']

theorem exact_clique_deletion_law {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (D : Finset V) :
    event (fun w : V → Finset (Fin r) => missing ∅ w=D) =
      ∏ v : V, if v∈D then (1/(2:ℝ)^r) else 1-1/(2:ℝ)^r := by
  rw [exact_mask_law]
  simp [Fintype.card_finset]

end
end OSP.RandomHalf


#print axioms OSP.RandomHalf.alpha_blowup
#print axioms OSP.RandomHalf.exact_drop_expectation
#print axioms OSP.RandomHalf.finite_bound
#print axioms OSP.RandomHalf.random_half_implies_small_transversals


#print axioms OSP.RandomHalf.exact_clique_deletion_law
