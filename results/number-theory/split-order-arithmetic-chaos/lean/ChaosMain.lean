import ChaosCount
import ChaosModular
import ChaosLength
import ChaosCRT
import ChaosWordLength
import Mathlib.NumberTheory.Pell

namespace OSP.Chaos
open Real Set Filter
open scoped Pointwise Topology
noncomputable section

def wellPacked (δ : ℝ) (c a : ℕ) : Prop :=
  ∀ q r : ℤ, q≠0 → r≠0 → (c:ℤ)∣r-(a:ℤ)*q →
    δ * (c : ℝ) < |(q : ℝ) * (r : ℝ)|

/-- McMullen's Conjecture 6.2 in the unit-residue lattice coordinates justified after Conjecture 6.3. -/
def SplitPackingConjecture : Prop :=
  ∀ α : ℝ, 0<α → ∃ δ : ℝ, 0<δ ∧
    ∀ᶠ c : ℕ in atTop, ∃ G : Finset ℕ, (c:ℝ)^(1-α)≤G.card ∧
      ∀ a∈G, 0<a ∧ a<c ∧ c.Coprime a ∧ wellPacked δ c a

/-- McMullen's stated implication from well-packed unit residues to bounded finite digits. -/
def PackingDigitBound : Prop :=
  ∀ δ : ℝ, 0<δ → ∃ M : ℕ,
    ∀ c a : ℕ, 0<a → a<c → c.Coprime a → wellPacked δ c a → finiteDigits M c a

/-- Mercat's Theorem 8.2 (bounded periodic word with explicit length control). -/
def MercatPeriodTransfer : Prop :=
  ∀ M : ℕ, ∃ N : ℕ,
    ∀ D c b a : ℕ, 1<D → Squarefree D → N≤c → 1<c → 0<b →
      Pell D c b → 0<a → a<c → c.Coprime a → finiteDigits M c a →
      ∃ w v : List ℕ, positiveDigits (M+1) w ∧
        cfWord w 1 0*(c:ℤ)=cfWord w 0 0*(a:ℤ) ∧ periodicPair (M+1) v (rootVal D c b a) (conjugateRoot D c b a) ∧
        v.length≤2*w.length+4

lemma qRoot_pell_pair {D c b a : ℕ} (hc : 0<c) (hb : 0<b) :
    qRoot D (rootVal D c b a) ∧ qRoot D (conjugateRoot D c b a) := by
  have hc' : (c:ℚ)≠0 := by positivity
  have hb' : (b:ℚ)≠0 := by positivity
  constructor
  · refine ⟨((c:ℚ)-a)/c,(b:ℚ)/c,div_ne_zero hb' hc',?_⟩
    push_cast
    unfold rootVal
    ring
  · refine ⟨((c:ℚ)-a)/c,-((b:ℚ)/c),neg_ne_zero.mpr (div_ne_zero hb' hc'),?_⟩
    push_cast
    unfold conjugateRoot
    ring

lemma pell_c_tends {D c b : ℕ} (hp : Pell D c b) (hU : 1<unit D c b) :
    Filter.Tendsto (fun n : ℕ => (cn D c b n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hU).eventually (eventually_ge_atTop (2*R))]
    with n hn
  have ht := pell_trace_formula hp n
  have hv : 0 < (unit D c b)^n := by positivity
  have hi := inv_pos.mpr hv
  linarith

theorem splitPacking_implies_compactArithmeticChaos (hPack : SplitPackingConjecture)
    (hDigit : PackingDigitBound) (hMercat : MercatPeriodTransfer)
    (hSeries : SeriesCompactCoding) (hSerret : SerretOrbitRepresentatives)
    (η : ℝ) (hη : 0<η) (hη' : η<1/4) :
    ∃ Y : Set ModularTangent, IsCompact Y ∧
      ∀ D c b : ℕ, 1<D → Squarefree D → 0<c → 0<b → Pell D c b →
       compactPellMultiplicity η D c b (unit D c b) Y := by
  classical
  obtain ⟨δ,hδ,hGood⟩ := hPack η hη
  obtain ⟨M,hM⟩ := hDigit δ hδ
  obtain ⟨N,hMerc⟩ := hMercat M
  let K := (10:ℝ)/log 2
  have hK : 0<K := div_pos (by norm_num) (log_pos (by norm_num))
  obtain ⟨Y,hY,hSeries'⟩ := hSeries (M+1)
  refine ⟨Y,hY,?_⟩
  intro D c b hD hsf hc hb hp
  let U := unit D c b
  let C (n : ℕ) := cn D c b n
  let B (n : ℕ) := bn D c b n
  have hU : 1<U := unit_gt_one (by omega) hc hb
  have cht : Tendsto (fun n : ℕ => (C n:ℝ)) atTop atTop := pell_c_tends hp hU
  have chtN : Tendsto C atTop atTop := tendsto_natCast_atTop_iff.mp cht
  have Hcount := small_content_retains crt_minus_one_bound η hη (by linarith)
  have Hexp := exponential_bound_from_Pell η (4*K) hη hη' (by positivity)
  unfold compactPellMultiplicity
  filter_upwards [chtN.eventually hGood,chtN.eventually Hcount,cht.eventually Hexp,
    chtN.eventually (eventually_ge_atTop N),chtN.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (0:ℕ)]
    with n hn hCount hExp hN hCn hn₀
  obtain ⟨G,hGt,hG⟩ := hn
  let A := G.filter (fun a => content (C n) a<C n)
  have hA : (C n:ℝ)^(1-η)/2≤A.card :=
    hCount G (fun a ha => ⟨(hG a ha).2.1,(hG a ha).2.2.1⟩) hGt
  have hBn : 0<B n := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simpa [B,hj] using pell_pos_right D c b hc hb j
  have hp' : Pell D (C n) (B n) := pell_next hp n
  let x := rootVal D (C n) (B n)
  let y := conjugateRoot D (C n) (B n)
  have hAx (a : ℕ) (ha : a∈A) : 0<a ∧ a<C n ∧ (C n).Coprime a ∧ wellPacked δ (C n) a :=
    hG _ (Finset.mem_filter.mp ha).1
  have hxy (a : ℕ) (ha : a∈A) : y a<x a :=
    lt_trans (rootVal_conjugate_range hp' (by omega) hBn (hAx a ha).1
      (hAx a ha).2.1).2 (by have := rootVal_gt_one hp' hCn (hAx a ha).2.1; linarith)
  let F (a : {a // a∈A}) := axisFrame (x a.1) (y a.1) (hxy a.1 a.2)
  let g (a : {a // a∈A}) := unorientedOrbit (F a)
  let S := A.attach.image g
  have hWords (a : {a // a∈A}) :
      ∃ w : List ℕ, periodicPair (M+1) w (x a.1) (y a.1) ∧
        (w.length:ℝ)≤K*log (C n:ℝ) := by
    obtain ⟨ha,hac,hacop,hpacked⟩ := hAx a.1 a.2
    obtain ⟨w,v,hw,hwrat,hv,hvL⟩ := hMerc D (C n) (B n) a.1 hD hsf hN hCn hBn hp' ha hac hacop (hM _ _ ha hac hacop hpacked)
    exact ⟨v,hv,cf_period_log_bound w v hCn hwrat (fun d hd => (hw.2 d hd).1) hvL⟩
  have hlen (a : {a // a∈A}) : hasLeastPeriod (F a) (4*(n:ℝ)*log (unit D c b)) := by
    have H := pell_axis_least_period hD hsf hp' hCn hBn (Finset.mem_filter.mp a.2).2 (hxy a.1 a.2)
    change hasLeastPeriod (F a) (4 * log (unit D (cn D c b n) (bn D c b n))) at H
    rw [pell_power, log_pow] at H
    convert H using 1 <;> ring
  have fibers : ∀ w∈S, ((A.attach.filter (fun a => g a=w)).card:ℝ) ≤ (2*K)*log (C n:ℝ) := by
    intro w hw
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hw
    obtain ⟨W,hW,hWL⟩ := hWords a
    obtain ⟨J,hJ,hOrbit⟩ := hSerret (M+1) W (x a.1) (y a.1) (hxy a.1 a.2) hW
    have hj : (A.attach.filter (fun a => g a=w)).card ≤ J.card := by
      apply Finset.card_le_card_of_injOn (fun z : {q // q∈A} => x z.1)
      · intro z hz
        have heq := (Finset.mem_filter.mp hz).2
        obtain ⟨_,hwz,_⟩ := hWords z
        exact hOrbit (x z.1) (y z.1) (hxy z.1 z.2) hwz.2.1 hwz.2.2.1 hwz.2.2.2.1
          (heq.trans e.symm)
      · intro i hi j hj he
        exact Subtype.ext (rootVal_injective (by omega) he)
    have hh : ((A.attach.filter (fun a => g a=w)).card:ℝ) ≤ 2*(W.length:ℝ) := by
      exact_mod_cast hj.trans hJ
    linarith
  have hf := fibers_bound_real A.attach g ((2*K)*log (C n:ℝ)) fibers
  rw [Finset.card_attach] at hf
  have hLower : (C n:ℝ)^(1-η) ≤ (S.card:ℝ)*((4*K)*log (C n:ℝ)) := by
    change (A.card:ℝ)≤(S.card:ℝ)*(2*K*log (C n:ℝ)) at hf
    nlinarith
  have hlog : 0<log (C n:ℝ) := log_pos (by exact_mod_cast hCn)
  have hCpos : 0 < (4*K)*log (C n:ℝ) := by positivity
  have hS : (C n:ℝ)^(1-η)/((4*K)*log (C n:ℝ))≤(S.card:ℝ) := (div_le_iff₀ hCpos).2 hLower
  have hPell : U^n≤2*(C n:ℝ) := by
    have ht := pell_trace_formula hp n
    have hi : 0≤(U^n)⁻¹ := by positivity
    linarith
  have he := (hExp (U^n) (one_le_pow₀ hU.le) hPell).trans hS
  rw [log_pow,show (4:ℝ)*(n*log U)=4*n*log U by ring] at he
  refine ⟨S,?_,he⟩
  intro or hor
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hor
  obtain ⟨w,hw,_⟩ := hWords a
  refine ⟨hSeries' w (x a.1) (y a.1) (hxy a.1 a.2) hw,?_⟩
  obtain ⟨hxq,hyq⟩ := qRoot_pell_pair (D:=D) (a:=a.1) (by omega : 0<C n) hBn
  exact ⟨x a.1,y a.1,hxy a.1 a.2,hxq,hyq,rfl,hlen a⟩

lemma exists_positive_pell (D : ℕ) (hD : 1<D) (hs : Squarefree D) :
    ∃ c b : ℕ, 1<c ∧ 0<b ∧ Pell D c b := by
  have hd : (0:ℤ)<D := by exact_mod_cast (show 0<D by omega)
  have hsn : ¬IsSquare (D:ℤ) := by
    rintro ⟨r,hr⟩
    have hsi : Squarefree (D:ℤ) := Int.squarefree_natCast.mpr hs
    have hu := hsi r ⟨1, by simpa using hr⟩
    have hru := Int.isUnit_iff.mp hu
    rcases hru with h|h <;> rw [h] at hr <;> norm_num at hr <;> omega
  obtain ⟨u,hx,hy⟩ := _root_.Pell.Solution₁.exists_pos_of_not_isSquare hd hsn
  let c := u.x.toNat
  let b := u.y.toNat
  have hc : (c:ℤ)=u.x := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ)=u.y := Int.toNat_of_nonneg (by omega)
  have he := u.prop_x
  refine ⟨c,b,by omega,by omega,?_⟩
  unfold Pell
  exact_mod_cast (show (c:ℤ)^2 = D*(b:ℤ)^2+1 by rw [hc,hb,he]; ring)

theorem splitPacking_implies_compactArithmeticChaos_all_fields
    (hPack : SplitPackingConjecture) (hDigit : PackingDigitBound)
    (hMercat : MercatPeriodTransfer) (hSeries : SeriesCompactCoding)
    (hSerret : SerretOrbitRepresentatives) (η : ℝ) (hη : 0<η) (hη' : η<1/4) :
    ∃ Y : Set ModularTangent, IsCompact Y ∧
      ∀ D : ℕ, 1<D → Squarefree D →
        ∃ c b : ℕ, 1<c ∧ 0<b ∧ Pell D c b ∧
          compactPellMultiplicity η D c b (unit D c b) Y := by
  obtain ⟨Y,hY,h⟩ := splitPacking_implies_compactArithmeticChaos
    hPack hDigit hMercat hSeries hSerret η hη hη'
  refine ⟨Y,hY,?_⟩
  intro D hD hs
  obtain ⟨c,b,hc,hb,hp⟩ := exists_positive_pell D hD hs
  exact ⟨c,b,hc,hb,hp,h D c b hD hs (by omega) hb hp⟩

#print axioms splitPacking_implies_compactArithmeticChaos_all_fields
#print axioms splitPacking_implies_compactArithmeticChaos
end
end OSP.Chaos
