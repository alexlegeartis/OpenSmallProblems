import FranklEventBounds
import FranklLiftMass
import FranklAverage
import FranklHypergraphCounts

open Finset
namespace OSP.Frankl.ReadScheme
noncomputable section

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β] [SemilatticeSup β]
variable (S : ReadScheme P I) {k : ℕ}

def readOrbitSize (p : P) (i : I) (k : ℕ) : ℕ :=
  Fintype.card (Fin k × ({q // q∈S.mask p i}→Fin k))

def orbitRate (Z : Finset (S.Coord k)) (p : P) (i : I) : ℝ :=
  ((S.orbitAbsentSet Z p i).card : ℝ) / (S.readOrbitSize p i k : ℝ)

theorem readOrbitSize_pos (p : P) (i : I) (hk : 0<k) : 0<S.readOrbitSize p i k := by
  classical
  have hFin : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact Fintype.card_pos

lemma orbit_absent_output (data : β→I→Prop) (mark : β→Prop) (w : P→Fin k→β)
    (p : P) (i : I) :
    (S.orbitAbsentSet (S.output data mark w) p i).card=S.absentOrbit data mark w p i := by
  classical
  unfold orbitAbsentSet absentOrbit
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact (S.mem_output data mark w _).not

lemma rate_output_formula (hk : 0<k) (data : β→I→Prop) (mark : β→Prop) (w : P→Fin k→β)
    (p : P) (i : I) :
    S.orbitRate (S.output data mark w) p i =
      ((eventCount (fun b => ¬data b i) (w p):ℝ)/k) *
      ∏ r : {r // r∈S.mask p i}, (eventCount (fun b=>¬mark b) (w r.1):ℝ)/k := by
  classical
  unfold orbitRate
  rw [S.orbit_absent_output,S.absent_orbit_card]
  simp only [eventCount,Nat.cast_mul,Nat.cast_prod,readOrbitSize,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_pi,Finset.prod_div_distrib]
  ring

theorem orbitRate_nonneg (Z : Finset (S.Coord k)) (p : P) (i : I) :
    0≤S.orbitRate Z p i := by unfold orbitRate; positivity

lemma orbitRate_empty (hk : 0<k) (p : P) (i : I) :
    S.orbitRate (∅ : Finset (S.Coord k)) p i=1 := by
  classical
  have h : ((S.readOrbitSize p i k : ℕ):ℝ) ≠ 0 := by exact_mod_cast (S.readOrbitSize_pos p i hk).ne'
  have hc : (S.orbitAbsentSet (∅ : Finset (S.Coord k)) p i).card = S.readOrbitSize p i k := by
    simp [orbitAbsentSet,readOrbitSize]
  rw [orbitRate,hc,div_self h]

def TapeGood (data : β→I→Prop) (q : P→β→ℚ) (η : ℝ) (w : P→Fin k→β) : Prop :=
  ∀ p i, |(eventCount (fun b=>¬data b i) (w p):ℝ) -
    (k:ℝ)*(eventMean (q p) (fun b=>¬data b i):ℝ)| < (k:ℝ)*η

theorem output_rate_near (hk : 0<k) (data : β→I→Prop) (mark : β→Prop)
    (i₀ : I) (hmark : ∀ b,mark b↔data b i₀) (q : P→β→ℚ)
    (hq : ∀ p b,0≤q p b) (hn : ∀ p,∑ b,q p b=1)
    {η : ℝ} (hη : 0≤η) (w : P→Fin k→β) (hw : TapeGood data q η w)
    (p : P) (i : I) :
    |S.orbitRate (S.output data mark w) p i -
      (eventMean (q p) (fun b=>¬data b i):ℝ)*
       ∏ r : {r // r∈S.mask p i}, (eventMean (q r.1) (fun b=>¬mark b):ℝ)|
      ≤ ((Fintype.card P:ℝ)+1)*η := by
  classical
  let x p i := (eventCount (fun b=>¬data b i) (w p):ℝ)/k
  let y p i := (eventMean (q p) (fun b=>¬data b i):ℝ)
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hbd (r : P) (j : I) : |x r j-y r j|≤η := by
    dsimp [x,y]
    rw [div_sub' hk'.ne',abs_div,abs_of_pos hk']
    apply (div_le_iff₀ hk').mpr
    simpa [mul_comm,mul_left_comm,mul_assoc] using (hw r j).le
  have hx (r : P) (j : I) : x r j∈Set.Icc 0 1 := by
    constructor
    · dsimp [x]; positivity
    · dsimp [x]
      apply (div_le_one hk').mpr
      exact_mod_cast (show eventCount (fun b=>¬data b j) (w r)≤k from by
        unfold eventCount
        simpa using card_filter_le (s:=(univ : Finset (Fin k))) (fun j' => ¬data (w r j') j))
  have hy (r : P) (j : I) : y r j∈Set.Icc 0 1 := by
    exact ⟨by dsimp [y]; exact_mod_cast eventMean_nonneg (q r) (fun b=>¬data b j) (hq r),
      by dsimp [y]; exact_mod_cast eventMean_le_one (q r) (fun b=>¬data b j) (hq r) (hn r)⟩
  have hmark' : (fun b=>¬mark b) = fun b=>¬data b i₀ := by
    funext b; exact propext ((hmark b).not)
  rw [S.rate_output_formula hk, hmark']
  change |x p i*(∏ r : {r // r∈S.mask p i}, x r.1 i₀) -
    y p i*(∏ r : {r // r∈S.mask p i}, y r.1 i₀)|≤_
  let A := Option {r // r∈S.mask p i}
  let f : A→ℝ := fun a=>a.elim (x p i) (fun r=>x r.1 i₀)
  let g : A→ℝ := fun a=>a.elim (y p i) (fun r=>y r.1 i₀)
  have hb := product_error (univ : Finset A) f g hη
    (fun a _=>by cases a with | none => exact hx p i | some r => exact hx r.1 i₀)
    (fun a _=>by cases a with | none => exact hy p i | some r => exact hy r.1 i₀)
    (fun a _=>by cases a with | none => exact hbd p i | some r => exact hbd r.1 i₀)
  simp only [A,Fintype.prod_option,f,g,Option.elim_none,Option.elim_some,card_univ,Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by
    have hc := card_le_univ (S.mask p i)
    exact_mod_cast (Nat.add_le_add_right hc 1)) hη)

#print axioms output_rate_near
end
end OSP.Frankl.ReadScheme
