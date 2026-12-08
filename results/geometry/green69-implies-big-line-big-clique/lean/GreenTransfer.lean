import GreenPlanar
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Basic
namespace OSP.Green69
open Finset
noncomputable section

theorem many_triple_pairs (hT : TuranNonedges) (A : Finset Plane) (q : ℕ)
    (hq : 0<q) (hA : 2*q≤A.card) (hNo : ¬ VisibleClique A (q+1)) :
    ((A.card:ℝ)^2)/(4*(q:ℝ)) ≤ ((TriplePairs A).card:ℝ) := by
  classical
  let e : (↑A : Type) ≃ Fin A.card :=
    Fintype.equivFinOfCardEq (by simp)
  let a (i : ℕ) : Plane := if h : i<A.card then (e.symm ⟨i,h⟩).val else (0,0)
  have a_mem {i : ℕ} (hi : i<A.card) : a i∈A := by simp [a,hi]
  have a_inj {i j : ℕ} (hi : i<A.card) (hj : j<A.card) (he : a i=a j) : i=j := by
    have H : e.symm ⟨i,hi⟩=e.symm ⟨j,hj⟩ := Subtype.ext (by simpa [a,hi,hj] using he)
    exact congrArg Fin.val (e.symm.injective H)
  let blocked (i j : ℕ) : Prop := ∃ z∈A, Between (a i) z (a j)
  let V := range A.card
  have hn : NoVisibleClique V blocked q := by
    intro T hSub hC
    by_contra! hAbsent
    have hTinj : Set.InjOn a (↑T : Set ℕ) := by
      intro i hi j hj he
      exact a_inj (mem_range.mp (hSub hi)) (mem_range.mp (hSub hj)) he
    apply hNo
    refine ⟨T.image a,?_,by rwa [card_image_of_injOn hTinj],?_⟩
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact a_mem (mem_range.mp (hSub hi))
    · intro p hp r hr hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      rintro ⟨z,hz,hb⟩
      rcases lt_trichotomy i j with hij|hij|hij
      · exact hAbsent (i,j) ((mem_blockedPairs _ _ _).mpr ⟨hi,hj,hij,z,hz,hb⟩)
      · exact hne (congrArg a hij)
      · exact hAbsent (j,i) ((mem_blockedPairs _ _ _).mpr ⟨hj,hi,hij,z,hz,between_symm hb⟩)
  have hcount := hT V blocked q hq hn
  have hcV : V.card=A.card := card_range _
  rw [hcV] at hcount
  apply (turan_quarter hq hA hcount).trans
  let b (p : ℕ×ℕ) : Plane×Plane := (a p.1,a p.2)
  have hsub : (blockedPairs V blocked).image b ⊆ TriplePairs A := by
    intro p hp
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hj,hl,z,hz,hbt⟩ := (mem_blockedPairs _ _ _).mp hij
    have hni : a i≠a j := fun he => hl.ne (a_inj (mem_range.mp hi) (mem_range.mp hj) he)
    have H := triple_of_between hni hbt
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨a_mem (mem_range.mp hi),a_mem (mem_range.mp hj)⟩,
      hni,z,hz,H⟩
  have hinj : Set.InjOn b (↑(blockedPairs V blocked) : Set (ℕ×ℕ)) := by
    intro p hp r hr he
    have hp' := (mem_blockedPairs _ _ _).mp hp
    have hr' := (mem_blockedPairs _ _ _).mp hr
    exact Prod.ext
      (a_inj (mem_range.mp hp'.1) (mem_range.mp hr'.1) (congrArg Prod.fst he))
      (a_inj (mem_range.mp hp'.2.1) (mem_range.mp hr'.2.1) (congrArg Prod.snd he))
  have HH := card_le_card hsub
  rw [card_image_of_injOn hinj] at HH
  exact_mod_cast HH

/-- This is intentionally a separate obligation, not a purported classical axiom:
derive a uniform arc chart from the compact cubic locus using the degree-three
geometry. Its proof is needed before claiming the full note is formalized. -/
def CubicChartCover : Prop :=
  ∀ k ≥ 2, ∃ d : ℝ, 0<d ∧ ∃ c : ℕ, ∀ (A T : Finset Plane) (F : MvPolynomial (Fin 2) ℝ),
    ¬HasLine A k → F≠0 → F.totalDegree≤3 → T⊆A → (∀ p∈T, onCubic F p) →
    c≤T.card → ∃ m : ℕ, d*(T.card:ℝ)≤m ∧ ArcChart A m

theorem dense_arc_clique (hT : TuranNonedges) (q : ℕ) (hq : 0<q) {β : ℝ} (hβ : 0<β) :
    ∃ N : ℕ, ∀ A : Finset Plane, N≤A.card → ∀ m : ℕ, β*(A.card:ℝ)≤m →
      ArcChart A m → VisibleClique A (q+1) := by
  have hC : (0:ℝ)<2/β := by positivity
  obtain ⟨u,hu⟩ := exists_nat_gt (8*(q:ℝ)*(2/β))
  let a := 2*q
  let H := u+a
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ)^H/β)
  refine ⟨N,fun A hA m hm hchart => ?_⟩
  have hAreal : (N:ℝ)≤(A.card:ℝ) := by exact_mod_cast hA
  have hm0 : (2:ℝ)^H < (m:ℝ) := by
    have H₁ := (div_lt_iff₀ hβ).1 hN
    calc
      _ < (N:ℝ)*β := H₁
      _ ≤ (A.card:ℝ)*β := mul_le_mul_of_nonneg_right hAreal hβ.le
      _ ≤ m := by simpa [mul_comm] using hm
  have hPos : (0:ℝ)<m := (by positivity : (0:ℝ)<(2:ℝ)^H).trans hm0
  obtain ⟨h,hlo,hhi⟩ := power_bracket m (by exact_mod_cast hPos)
  have hH : H≤h := by
    by_contra! Hlt
    have HH : 2^(h+1)≤2^H := Nat.pow_le_pow_right (by decide) (by omega)
    have HH' : (2:ℝ)^(h+1)≤(2:ℝ)^H := by exact_mod_cast HH
    have HR : (m:ℝ)<(2:ℝ)^(h+1) := by exact_mod_cast hhi
    exact (not_lt_of_ge HH') (hm0.trans HR)
  have hh : 8*(q:ℝ)*(2/β) < ((h+1-a : ℕ):ℝ) :=
    hu.trans_le (by exact_mod_cast (show u≤h+1-a by dsimp [H] at hH; omega))
  have hCA : (A.card:ℝ) ≤ (2/β)*2^h := by
    have hhiR : (m:ℝ)<(2:ℝ)^(h+1) := by exact_mod_cast hhi
    rw [pow_succ] at hhiR
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    simpa [mul_comm] using (hm.trans hhiR.le)
  exact visible_from_chart hT A m h a q hchart hlo hq (Nat.lt_two_pow_self.le) _ hCA hh

theorem green69_to_bigline_given_cubic_chart (hT : TuranNonedges) (hArc : CubicChartCover)
    (h69 : Green69) : BigLineBigClique := by
  intro k hk l hl
  let q := l-1
  have hq : 0<q := by dsimp [q]; omega
  have hqR : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq
  obtain ⟨d,hd,b,hb⟩ := hArc k hk
  let δ : ℝ := 1/(4*(q:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨c,hc,M,hM⟩ := h69 k hk δ hδ
  obtain ⟨N,hN⟩ := dense_arc_clique hT q hq (mul_pos hd hc)
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((b:ℝ)/c)
  refine ⟨max (max M N) (max Q (2*q)),fun A hA => ?_⟩
  by_contra! h
  have hlq : q+1=l := by dsimp [q]; omega
  have hNo : ¬ VisibleClique A (q+1) := hlq ▸ h.2
  have hn : 2*q≤A.card := le_trans (le_max_right _ _) ((le_max_right _ _).trans hA)
  have hp := many_triple_pairs hT A q hq hn hNo
  obtain ⟨F,T,hF,hdeg,hSub,hTc,hFT⟩ := hM A
    ((le_max_left _ _).trans ((le_max_left _ _).trans hA)) h.1
    (by simpa [δ,div_eq_mul_inv,mul_comm] using hp)
  have hbT : b≤T.card := by
    have hQA : (Q:ℝ)≤(A.card:ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hA) : Q≤A.card)
    have hQ' := (div_lt_iff₀ hc).1 hQ
    have HH : (b:ℝ) ≤ (T.card:ℝ) :=
      hQ'.le.trans ((mul_le_mul_of_nonneg_right hQA hc.le).trans (by simpa [mul_comm] using hTc))
    exact_mod_cast HH
  obtain ⟨m,hm,hchart⟩ := hb A T F h.1 hF hdeg hSub hFT hbT
  have hCm : (d*c)*(A.card:ℝ)≤m := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hTc hd.le).trans hm
  exact hNo (hN A ((le_max_right _ _).trans ((le_max_left _ _).trans hA)) m hCm hchart)

#print axioms many_triple_pairs
#print axioms dense_arc_clique
#print axioms green69_to_bigline_given_cubic_chart
end
end OSP.Green69
