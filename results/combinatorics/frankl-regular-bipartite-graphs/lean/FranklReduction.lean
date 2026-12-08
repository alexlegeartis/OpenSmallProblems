import FranklClosureFreq
import FranklLarge
import FranklCalibratedEvents
import FranklGraphEquiv

open Finset
namespace OSP.Frankl
noncomputable section
set_option maxHeartbeats 1500000

/-- Every threshold strictly above the maximum marginal of the input is
    attained from below by an actual uniform regular simple generator
    hypergraph, with common neighbors on both shores and edge transitivity. -/
theorem frankl_regular_generators {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (h2 : 1<F.card) (hF : Helper.Closed F)
    {τ : ℚ} (hτ : 0<τ) (hτ1 : τ<1)
    (hlow : ∀ x, (countContaining F x:ℚ)/F.card<τ)
    (t : ℕ) (ht : 0<t) :
    ∃ (H : HelperCalibration F τ t) (k : ℕ)
      (m : Pool H.L→Helper.Alphabet F H.j→ℕ) (a b : ℕ),
      0<k ∧ (tapeTypes (k:=k) m).Nonempty ∧ 0<a ∧ 0<b ∧
      Function.Injective (H.generator (k:=k) m) ∧
      let e := H.generator (k:=k) m
      (∀ x, (Bipartite.leftNeighbors (incidence e) x).card=a) ∧
      (∀ x, (Bipartite.rightNeighbors (incidence e) x).card=b) ∧
      Bipartite.Common t (incidence e) ∧ Bipartite.ShoreTransitive (incidence e) ∧
      ∀ o : H.S.Coord k, (countContaining (UnionClosure e) o : ℝ)/(UnionClosure e).card < (τ:ℝ) := by
  classical
  obtain ⟨H⟩ := helper_calibration F h2 τ hτ hτ1 hlow t
  have hNe : F.Nonempty := card_pos.mp (by omega)
  letI : SemilatticeSup (Helper.Alphabet F H.j) := Helper.semilattice hF
  let C := (Fintype.card (Pool H.L):ℝ)+1
  let δ := (1-τ:ℚ)
  let θ := H.θ
  let η := ((θ:ℝ)-(δ:ℝ))/(2*(C+1))
  have hC : 0<C := by dsimp [C]; positivity
  have hδ : 0<(δ:ℝ) := by exact_mod_cast (show 0<δ from by dsimp [δ]; linarith)
  have hδθ : (δ:ℝ)<(θ:ℝ) := by exact_mod_cast H.good
  have hη : 0<η := div_pos (sub_pos.mpr hδθ) (by positivity)
  have hhη : (2*(C+1))*η=(θ:ℝ)-(δ:ℝ) := by
    simpa [η,mul_comm] using div_mul_cancel₀ ((θ:ℝ)-(δ:ℝ))
        (show 2*(C+1) ≠ 0 from by positivity)
  have hθ : (θ:ℝ)<1 := by exact_mod_cast H.theta_unit hτ1
  have hη1 : η≤1 := by
    have haux : 0≤C*η := mul_nonneg hC.le hη.le
    nlinarith
  have hMargin : (δ:ℝ)+η<(θ:ℝ)-C*η := by
    nlinarith [mul_pos (add_pos hC zero_lt_one) hη]
  obtain ⟨k,m,hk,hmc,hcast,hmult,hSmall⟩ :=
    large_exact_types (I:=Helper.Bit α H.j) H.q (H.q_pos hNe) (H.q_sum hNe) t hη
  obtain ⟨hi,hCommon,hTrans,a,b,ha,hb,hA,hB⟩ :=
    H.chosen_generator_structure hNe hτ1 hk ht m hmc hcast (fun p=>hmult p none)
  have hmon (p : Pool H.L) : Monotone (H.q p) := by
    intro a b h
    have hsup : a⊔b=b := sup_eq_right.mpr h
    have hh := H.q_monotone hF p a b
    change H.q p a≤H.q p (a⊔b) at hh
    rwa [hsup] at hh
  have hCalR (p : Pool H.L) (i : Helper.Bit α H.j) :
      (eventMean (H.q p) (fun b=>¬Helper.data b i):ℝ)*
       ∏ r : {r // r∈H.S.mask p i}, (eventMean (H.q r.1) (fun b=>¬Helper.mark b):ℝ) = (θ:ℝ) := by
    have hh := congrArg (fun x : ℚ=>(x:ℝ)) (H.calibrated_event_orbit hNe p i)
    push_cast at hh
    exact hh
  have hBound := H.S.closure_frequency_bound hk Helper.data Helper.mark none
    (fun b => (Helper.marker_is_data b).symm)
    (Helper.join_data hF) (Helper.join_mark hF) H.q m (H.q_pos hNe)
    (H.q_sum hNe) hmon hmc hcast hi hθ.le hδ hη hη1 hMargin hSmall hCalR
  refine ⟨H,k,m,a,b,hk,tapeTypes_nonempty m hmc,ha,hb,hi,hA,hB,hCommon,hTrans,?_⟩
  intro o
  let U := UnionClosure (H.generator (k:=k) m)
  have hU : (0:ℝ)<U.card := by
    exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨∅,empty_mem_unionClosure _⟩)
  have hsum : countContaining U o + H.S.countAbsent U o = U.card := by
    let A := U.filter (fun z=>o∈z)
    let B := U.filter (fun z=>o∉z)
    have ha : countContaining U o=A.card := by
      unfold countContaining A
      congr 1
      ext z
      simp only [mem_filter]
    have hb : H.S.countAbsent U o=B.card := by
      unfold ReadScheme.countAbsent B
      congr 1
      ext z
      simp only [mem_filter]
    have hsub : A ⊆ U := filter_subset _ _
    have hEq : U \ A=B := by
      ext z
      simp only [A,B,mem_sdiff,mem_filter]
      tauto
    rw [ha,hb,← hEq,card_sdiff_of_subset hsub]
    exact Nat.add_sub_of_le (card_le_card hsub)
  have hsumR : (countContaining U o:ℝ)+(H.S.countAbsent U o:ℝ)=U.card := by exact_mod_cast hsum
  apply (div_lt_iff₀ hU).mpr
  have hbnd := (lt_div_iff₀ hU).mp (hBound o)
  have hδ' : (δ:ℝ)=1-(τ:ℝ) := by simp [δ]
  rw [hδ'] at hbnd
  linarith

open Bipartite

theorem restricted_graph_mono_rule {t u : ℕ} (h : t≤u) :
    RestrictedGraphFrankl t → RestrictedGraphFrankl u := by
  intro H ι α _ _ _ _ R hn hm hCommon hco hd hr ht
  apply H ι α R hn hm _ hco hd hr ht
  exact ⟨fun E he hc => hCommon.1 E he (hc.trans h),
    fun Q hq hc => hCommon.2 Q hq (hc.trans h)⟩

/-- The full conjecture iff the regular, connected, diameter-three,
    one-shore-transitive graph version with common neighborhoods for all
    subsets of at most t vertices on either shore. -/
theorem frankl_regular_bipartite_equiv (t : ℕ) (ht : 0<t) :
    FranklConjecture ↔ RestrictedGraphFrankl t := by
  classical
  constructor
  · exact frankl_implies_restricted_graph t ht
  · intro hR α _ _ F hN hF
    by_contra! hh
    obtain ⟨A,hA,hAn⟩ := hN
    have hNe : F.Nonempty := ⟨A,hA⟩
    have hC : 0<F.card := card_pos.mpr hNe
    have hcount (x : α) : 2*countContaining F x<F.card := by
      by_cases hmem : ∃ B∈F,x∈B
      · exact hh x hmem
      · have h : countContaining F x=0 := by
          unfold countContaining
          rw [card_eq_zero]
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact hmem ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
        omega
    have h2 : 1<F.card := by
      by_contra! hn
      have hOne : F.card=1 := by omega
      obtain ⟨A',he⟩ := card_eq_one.mp hOne
      have hA' : A=A' := mem_singleton.mp (by simpa only [he] using hA)
      subst A'
      obtain ⟨x,hx⟩ := hAn
      have hc : countContaining F x=1 := by
        unfold countContaining
        have hfil : (F.filter fun z=>x∈z)={A} := by
          ext z
          simp only [mem_filter,he,mem_singleton]
          exact ⟨And.left,fun e=>⟨e,e.symm ▸ hx⟩⟩
        rw [hfil,card_singleton]
      have h := hcount x
      omega
    have hlow (x : α) : (countContaining F x:ℚ)/F.card<1/2 := by
      apply (div_lt_iff₀ (by exact_mod_cast hC : (0:ℚ)<F.card)).mpr
      have hh : (2:ℚ)*countContaining F x<F.card := by exact_mod_cast hcount x
      linarith
    let u := max t 2
    have hu : 2≤u := le_max_right _ _
    obtain ⟨H,k,m,a,b,hk,hTm,ha,hb,hi,hA,hB,hCommon,hTrans,hFreq⟩ :=
      frankl_regular_generators F h2 hF (τ:=1/2) (by norm_num) (by norm_num)
        hlow u (by omega)
    let e := H.generator (k:=k) m
    letI : Nonempty (ReadScheme.OutTape (k:=k) m) := by
      obtain ⟨w,hw⟩ := hTm
      exact ⟨⟨w,hw⟩⟩
    letI : Nonempty (H.S.Coord k) :=
      ⟨⟨⟨none,⟨0,by simp [poolCount]⟩⟩,none,⟨0,hk⟩,fun _=>⟨0,hk⟩⟩⟩
    have hNat (o : H.S.Coord k) :
        2*countContaining (UnionClosure e) o < (UnionClosure e).card := by
      have hU : (UnionClosure e).Nonempty := ⟨∅,empty_mem_unionClosure _⟩
      have hU' : (0:ℝ)<(UnionClosure e).card := by exact_mod_cast card_pos.mpr hU
      have hf := (div_lt_iff₀ hU').mp (hFreq o)
      have hh : (2:ℝ)*countContaining (UnionClosure e) o < (UnionClosure e).card := by
        push_cast at hf
        linarith
      exact_mod_cast hh
    exact (twins_counterexample_graph e ha hb hu hA hB hCommon hTrans hNat)
      (restricted_graph_mono_rule (le_max_left t 2) hR)

#print axioms frankl_regular_generators
#print axioms frankl_regular_bipartite_equiv
end
end OSP.Frankl
