import ChaosBadContent
import ChaosGrowth
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace OSP.Chaos
open Filter Set Real
noncomputable section

def minusOneRoots (c : ℕ) : Finset ℕ := (Finset.range c).filter (fun a => c∣a^2+1)

/-- Standard bound by CRT and the two simple roots of x²=−1 at an odd prime power.
The prime 2 contributes at most one root. -/
def CRTMinusOneBound : Prop :=
  ∀ c : ℕ, 0<c → (minusOneRoots c).card ≤ 2^c.primeFactors.card

lemma power_card_primeFactors (ρ : ℝ) (hρ : 0<ρ) :
    ∃ C : ℝ, 0<C ∧ ∀ c : ℕ, 0<c → (2:ℝ)^c.primeFactors.card≤C*(c:ℝ)^ρ := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hρ).eventually (eventually_ge_atTop (2:ℝ)))
  obtain ⟨T,hT⟩ := exists_nat_gt R
  refine ⟨(2:ℝ)^T,by positivity,?_⟩
  intro c hc
  let hi := c.primeFactors.filter (fun p => T≤p)
  let lo := c.primeFactors.filter (fun p => ¬ T≤p)
  have hs : lo.card+hi.card=c.primeFactors.card := by
    simpa only [lo,hi,add_comm] using
      (Finset.card_filter_add_card_filter_not (s:=c.primeFactors) (p:=fun p => T≤p))
  have hl : lo.card≤T := by
    rw [←Finset.card_range T]
    exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2))
  have hprod : (∏ p∈hi,p)∣c := by
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd c)
  have hprodLe : ((∏ p∈hi,p : ℕ):ℝ) ≤ c := by exact_mod_cast Nat.le_of_dvd hc hprod
  have hHi : (2:ℝ)^hi.card≤(c:ℝ)^ρ := calc
    _ = ∏ p∈hi, (2:ℝ) := (Finset.prod_const 2).symm
    _ ≤ ∏ p∈hi, (p:ℝ)^ρ := Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => by
      apply hR
      have hd : T≤p := (Finset.mem_filter.mp hp).2
      exact hT.le.trans (by exact_mod_cast hd))
    _ = ((∏ p∈hi,p : ℕ):ℝ)^ρ := by push_cast; exact Real.finsetProd_rpow hi (fun j : ℕ => (j:ℝ)) (fun _ _ => by positivity) ρ
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hprodLe hρ.le
  rw [←hs,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hl) hHi (by positivity) (by positivity)

theorem small_content_retains (hCRT : CRTMinusOneBound) (α : ℝ) (ha : 0<α) (ha' : α<1) :
    ∀ᶠ c : ℕ in atTop, ∀ G : Finset ℕ, (∀ a∈G, a<c ∧ c.Coprime a) →
      (c:ℝ)^(1-α)≤G.card →
      (c:ℝ)^(1-α)/2≤(G.filter (fun a => content c a<c)).card := by
  let ρ := (1-α)/2
  have hρ : 0<ρ := by dsimp [ρ]; linarith
  obtain ⟨C,hC,hBound⟩ := power_card_primeFactors ρ hρ
  have ht : Tendsto (fun c : ℕ => (c:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge := ht.eventually (largeCostsKill α (1-ρ) (by dsimp [ρ]; linarith) C hC)
  filter_upwards [eventually_gt_atTop (0:ℕ),hlarge] with c hc hlarge
  intro G hG hcnt
  have hbad : (G.filter (fun a => ¬content c a<c)).card ≤ (minusOneRoots c).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨hg,hh⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hG a hg).1,
      bad_content_modulus hc (hG a hg).2 (le_of_not_gt hh)⟩
  have hbad' : ((G.filter (fun a => ¬content c a<c)).card:ℝ)≤C*(c:ℝ)^ρ := by
    have hh : ((G.filter (fun a => ¬content c a<c)).card:ℝ)≤(2:ℝ)^c.primeFactors.card := by
      exact_mod_cast hbad.trans (hCRT c hc)
    exact hh.trans (hBound c hc)
  rw [show (1:ℝ)-(1-ρ)=ρ by ring] at hlarge
  have hcard := Finset.card_filter_add_card_filter_not (s:=G) (p:=fun a => content c a<c)
  have hc' : (((G.filter (fun a => content c a<c)).card:ℕ):ℝ)+
      (G.filter (fun a => ¬content c a<c)).card=G.card := by exact_mod_cast hcard
  linarith

#print axioms small_content_retains
end
end OSP.Chaos
